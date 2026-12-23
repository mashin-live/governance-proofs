#!/usr/bin/env bash
#
# verify_assumptions.sh -- machine-check the "proven side is unimpeachable" claim.
#
# Four gates, all must pass (Gates 1-2 check the proofs; Gates 3-4 check what the documents say
# about them):
#
#   1. AXIOM GATE: `Print Assumptions` on EVERY theorem in every module the build
#      compiles (the population is derived from _CoqProject + the sources, never
#      listed by hand), each judged against its module's tier in axiom_policy.txt:
#        kernel     -> only EqAxiom.bisimulation_is_eq
#        certified  -> nothing (closed under the global context, 0 axioms)
#        float      -> only PrimFloat.* / PrimInt63.* kernel primitives
#      plus a short list of named per-theorem exceptions. This is `Print
#      Assumptions` turned into a build failure, and it prints its denominator.
#
#   2. KERNEL PURITY GATE: assert that no kernel module (everything under
#      theories/ EXCEPT the lambda_intent/ research artifact) contains
#      `Admitted`, `admit`, `Axiom`, or `Parameter`. The kernel that is
#      extracted to OCaml and bridged to the BEAM must be admit-free and
#      axiom-free in its own source.
#
#      Gate 1 also holds the AXIOM REGISTER (founder ruling load-bearing-theorem-set:1, option D):
#      every theorem whose `Print Assumptions` is not closed is NAMED in axiom_policy.txt as a
#      `depends <theorem> <axiom>[,<axiom>...]` row, and every axiom a row names carries an
#      `axiom <name> <reason>` line. The register is compared against what Coq reports, as an
#      identity-keyed set, in both directions: a theorem that newly depends on an axiom is red
#      by name (even an axiom its tier allows), and a row Coq no longer reports is red by name.
#      Nothing that depends on an axiom is hidden inside a tier allowance.
#
#   3. CLAIM MAP GATE (./check_claims.sh): every theorem CLAIMS.md names is in
#      the derived population of the module it names, at the tier it states.
#
#   4. DERIVED COUNTS GATE (./derived_counts.sh --check): the count tables in
#      README.md and CLAIMS.md equal the derivation, and no top-level document
#      states a theorem/module count anywhere else.
#
# The lambda^intent calculus (theories/lambda_intent*/) is a separate OSI-paper
# artifact that deliberately uses admits/axioms; it is NOT part of the extracted
# kernel and is excluded here. If you make a kernel theorem depend on it, gate 1
# will catch it (a new axiom appears in Print Assumptions).
#
# Usage:  ./verify_assumptions.sh                   (after `make`; the .vo files must be built)
#         ./verify_assumptions.sh --write-register  (re-bank the `depends` rows of the axiom
#                                                    register from what Coq reports, then gate)
# Exit:   0 = clean, non-zero = a gate failed.

set -euo pipefail

cd "$(dirname "$0")"

WRITE_REGISTER=0
case "${1:-}" in
  "") ;;
  --write-register) WRITE_REGISTER=1 ;;
  *) echo "usage: $0 [--write-register]" >&2; exit 2 ;;
esac

# --- Coq toolchain (Rocq 8.19 via opam) ---------------------------------------
if command -v coqc >/dev/null 2>&1; then
  COQC="$(command -v coqc)"
  COQCHK="$(command -v coqchk || true)"
else
  COQC="$HOME/.opam/coq-8.19/bin/coqc"
  COQCHK="$HOME/.opam/coq-8.19/bin/coqchk"
fi

if [ ! -x "$COQC" ]; then
  echo "ERROR: coqc not found. Run: eval \$(opam env --switch=coq-8.19)" >&2
  exit 2
fi

# --- Gate 1: every theorem's axiom dependencies, against its module's allowance ----
#
# The POPULATION is derived, never listed (GAP-5602, Dev Rule 30). Authority chain:
#   _CoqProject              names every module the build compiles (top-level theories/*.v are in
#                            scope; theories/lambda_intent*/ is the excluded research calculus)
#   ./theorem_population.sh  names every Theorem/Lemma/Corollary/Proposition/Fact in those
#                            modules, fully qualified (comments stripped, Modules tracked)
#   axiom_policy.txt         says what each module's theorems may depend on, plus named
#                            per-theorem exceptions; arrival-gated against both of the above
# Every theorem in the population is `Print Assumptions`-ed. A new theorem is checked the moment
# it is written; a new module is red by name until axiom_policy.txt classifies it.

POLICY="axiom_policy.txt"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

echo "==> Gate 1: axiom dependency of EVERY theorem (Print Assumptions over the derived population)"

# 1a. Modules: the build's own list, cross-checked against the files on disk and the policy.
grep -E '^theories/[A-Za-z0-9_]+\.v$' _CoqProject | sed -e 's|^theories/||' -e 's|\.v$||' | sort -u >"$WORK/modules"
grep -E '^theories/lambda_intent[A-Za-z0-9_]*/' _CoqProject | sort -u >"$WORK/excluded" || true
for f in theories/*.v; do basename "$f" .v; done | sort -u >"$WORK/on_disk"
awk '$1 == "module" { print $2 }' "$POLICY" | sort >"$WORK/policy_modules_all"
sort -u "$WORK/policy_modules_all" >"$WORK/policy_modules"
NMOD="$(grep -c . "$WORK/modules" || true)"
NEXCL="$(grep -c . "$WORK/excluded" || true)"

arrival=0
for m in $(comm -23 "$WORK/on_disk" "$WORK/modules"); do
  echo "  UNBUILT MODULE: theories/$m.v is on disk but not in _CoqProject (unproven and unchecked; add it or delete it)" >&2
  arrival=$((arrival + 1))
done
for m in $(comm -23 "$WORK/modules" "$WORK/policy_modules"); do
  echo "  UNCLASSIFIED MODULE: $m is built by _CoqProject but has no 'module $m <tier>' line in $POLICY" >&2
  arrival=$((arrival + 1))
done
for m in $(comm -13 "$WORK/modules" "$WORK/policy_modules"); do
  echo "  STALE POLICY MODULE: $POLICY classifies $m, which _CoqProject does not build" >&2
  arrival=$((arrival + 1))
done
for m in $(uniq -d "$WORK/policy_modules_all"); do
  echo "  DUPLICATE POLICY MODULE: $m is classified more than once in $POLICY" >&2
  arrival=$((arrival + 1))
done
if [ "$arrival" -ne 0 ]; then
  echo "FAIL: $arrival module(s) not accounted for between _CoqProject, theories/ and $POLICY ($NMOD built modules)." >&2
  exit 1
fi

# 1b. Theorems: derived from the sources of exactly those modules.
MODFILES=()
while IFS= read -r m; do MODFILES+=("theories/$m.v"); done <"$WORK/modules"
./theorem_population.sh "${MODFILES[@]}" >"$WORK/population"
NTHM="$(grep -c . "$WORK/population" || true)"
if [ "$NTHM" -eq 0 ]; then
  echo "FAIL: the derived theorem population is EMPTY ($NMOD modules scanned); an empty scan is not a clean one." >&2
  exit 1
fi

# 1c. One generated file: Require every module, then a marker + Print Assumptions per theorem.
GEN="$WORK/AllTheoremAssumptions.v"
{
  printf 'From MashinGov Require'
  while IFS= read -r m; do printf ' %s' "$m"; done <"$WORK/modules"
  printf '.\n'
  while IFS= read -r t; do
    printf 'Goal True. idtac "@@THEOREM %s". Abort.\nPrint Assumptions %s.\n' "$t" "$t"
  done <"$WORK/population"
} >"$GEN"

OUT="$WORK/assumptions.out"
"$COQC" -R theories MashinGov "$GEN" >"$OUT" 2>&1 || {
  echo "ERROR: failed to compile the generated Print Assumptions file ($NTHM theorems)." >&2
  echo "       Either a name theorem_population.sh derived does not resolve, or the library is not built (run: make)." >&2
  cat "$OUT" >&2
  exit 1
}

# 1d. Parse: one "<theorem> <axiom>" row per dependency, "<theorem> -" when closed. Coq prints an
# axiom in ONE of two forms and both must be caught or the gate silently under-scans:
#   (a) same line:  `Name : <type>`        (b) wrapped: `Name` then `  : <type>` on the next line
# A column-0 line is an axiom NAME (type continuations are indented); `Axioms:` has no space-colon
# and `Closed under the global context` has no colon, so neither is mistaken for one.
awk '
  /^@@THEOREM / { if (cur != "" && !n) print cur, "-"; cur = $2; n = 0; prev = ""; seen++; next }
  cur == ""     { next }
  /^[A-Za-z_][A-Za-z0-9_.'"'"']* :/ { print cur, $1; n++; prev = ""; next }
  prev != "" && /^[[:space:]]+:/    { print cur, prev; n++ }
  /^[A-Za-z_][A-Za-z0-9_.'"'"']*$/  { prev = $0; next }
  { prev = "" }
  END { if (cur != "" && !n) print cur, "-"; print seen + 0 > "/dev/stderr" }
' "$OUT" >"$WORK/deps" 2>"$WORK/seen"
NSEEN="$(cat "$WORK/seen")"
if [ "$NSEEN" -ne "$NTHM" ]; then
  echo "FAIL: derived $NTHM theorems but Coq reported on $NSEEN; the scan and the population disagree." >&2
  exit 1
fi

# 1d'. The axiom register (load-bearing-theorem-set:1): the set of theorems that depend on ANY
# axiom, each with exactly the axioms Coq reports (sorted, comma-joined), keyed by theorem name.
# Observed and banked are compared as sets; a difference is red by name in both directions.
awk '$2 != "-"' "$WORK/deps" | sort -u |
  awk '{ if ($1 == cur) { line = line "," $2 } else { if (cur != "") print cur, line; cur = $1; line = $2 } }
       END { if (cur != "") print cur, line }' >"$WORK/observed_register"

if [ "$WRITE_REGISTER" -eq 1 ]; then
  {
    grep -v -E '^depends[[:space:]]' "$POLICY"
    sed -e 's/^/depends /' "$WORK/observed_register"
  } >"$WORK/policy.new"
  cp "$WORK/policy.new" "$POLICY"
  echo "  wrote $(grep -c . "$WORK/observed_register" || true) depends row(s) to $POLICY"
fi

awk '$1 == "depends" { print $2, $3 }' "$POLICY" | sort >"$WORK/banked_register"
NOBS="$(grep -c . "$WORK/observed_register" || true)"
NBANK="$(grep -c . "$WORK/banked_register" || true)"
awk -v policy="$POLICY" '
  BEGIN {
    while ((getline line < policy) > 0) {
      sub(/#.*/, "", line); n = split(line, f, " ")
      if (n >= 3 && f[1] == "axiom") reason[f[2]] = 1
      if (n >= 1 && f[1] == "axiom" && n < 3) { printf("  AXIOM WITHOUT A REASON: the axiom line for %s states no reason\n", f[2]) > "/dev/stderr"; bad++ }
    }
  }
  FNR == NR { obs[$1] = $2; next }
  {
    if ($1 in bank) { printf("  DUPLICATE REGISTER ROW: %s has more than one depends row in %s\n", $1, policy) > "/dev/stderr"; bad++ }
    bank[$1] = $2
    n = split($2, xs, ",")
    for (i = 1; i <= n; i++) {
      ok = (xs[i] in reason)
      for (r in reason) if (r ~ /\.\*$/ && index(xs[i], substr(r, 1, length(r) - 1)) == 1) ok = 1
      if (!ok) { printf("  AXIOM WITHOUT A REASON: %s (named by the depends row of %s) has no \"axiom %s <reason>\" line in %s\n", xs[i], $1, xs[i], policy) > "/dev/stderr"; bad++ }
    }
  }
  END {
    for (t in obs) {
      if (!(t in bank)) { printf("  UNREGISTERED AXIOM DEPENDENCE: %s depends on %s; name it in %s (depends %s %s) with a reason for each axiom, or run ./verify_assumptions.sh --write-register\n", t, obs[t], policy, t, obs[t]) > "/dev/stderr"; bad++ }
      else if (bank[t] != obs[t]) { printf("  REGISTER MISMATCH: %s depends on %s per Coq, but %s banks %s\n", t, obs[t], policy, bank[t]) > "/dev/stderr"; bad++ }
    }
    for (t in bank) if (!(t in obs)) { printf("  STALE REGISTER ROW: %s banks %s for %s, but Coq reports it closed or the theorem is gone\n", policy, bank[t], t) > "/dev/stderr"; bad++ }
    exit (bad > 0)
  }
' "$WORK/observed_register" "$WORK/banked_register" || {
  echo "FAIL: the axiom register in $POLICY disagrees with Print Assumptions ($NOBS observed, $NBANK banked, over $NTHM scanned theorems)." >&2
  exit 1
}
echo "  axiom register: $NOBS of $NTHM theorems depend on an axiom; all $NBANK are named in $POLICY with a reason per axiom"

# 1e. Judge every dependency against its module's tier and the named exceptions, and judge every
# exception against what was observed (an exception nothing needs any more is un-banked debt).
awk -v policy="$POLICY" '
  BEGIN {
    while ((getline line < policy) > 0) {
      sub(/#.*/, "", line)
      n = split(line, f, " ")
      if (n == 0) continue
      if (f[1] == "tier")      { tiers[f[2]] = 1; for (i = 3; i <= n; i++) allow[f[2], ++na[f[2]]] = f[i] }
      if (f[1] == "module")    { tier_of[f[2]] = f[3] }
      if (f[1] == "exception") { exc[f[2], f[3]] = 1 }
    }
    for (m in tier_of) if (!(tier_of[m] in tiers)) {
      printf("  UNKNOWN TIER: module %s names tier %s\n", m, tier_of[m]) > "/dev/stderr"; bad++
    }
  }
  FNR == NR { pop[$1] = 1; next }                       # first file: the derived population
  {
    t = $1; ax = $2; split(t, q, "."); m = q[2]; tr = tier_of[m]
    if (ax == "-") { closed[t] = 1; next }
    ok = 0
    for (i = 1; i <= na[tr]; i++) {
      a = allow[tr, i]
      if (a == ax) ok = 1
      else if (a ~ /\.\*$/ && index(ax, substr(a, 1, length(a) - 1)) == 1) ok = 1
    }
    if (ok) { tierdep[t] = 1; if (tr == "float") prims[ax] = 1; next }
    if ((t, ax) in exc) { excseen[t, ax] = 1; excused[t] = 1; next }
    printf("  FORBIDDEN AXIOM: %s depends on %s (module %s, tier %s does not allow it, no exception names it)\n", t, ax, m, tr) > "/dev/stderr"
    bad++
  }
  END {
    for (k in exc) {
      split(k, kk, SUBSEP)
      if (!(kk[1] in pop))      { printf("  STALE EXCEPTION: %s is not a theorem in the derived population\n", kk[1]) > "/dev/stderr"; bad++ }
      else if (!(k in excseen)) { printf("  STALE EXCEPTION: %s no longer depends on %s; remove the exception\n", kk[1], kk[2]) > "/dev/stderr"; bad++ }
    }
    nc = 0; for (t in closed) nc++
    nt = 0; for (t in tierdep) if (!(t in excused)) nt++
    ne = 0; for (t in excused) ne++
    np = 0; for (p in prims) np++
    printf("%d %d %d %d %d\n", nc, nt, ne, np, bad + 0)
  }
' "$WORK/population" "$WORK/deps" >"$WORK/verdict"

read -r NCLOSED NTIER NEXC NPRIM NBAD <"$WORK/verdict"
echo "  scanned: $NTHM theorems across $NMOD modules (derived: _CoqProject -> theorem_population.sh; $NEXCL lambda_intent module(s) excluded as the research calculus)"
echo "  closed under the global context: $NCLOSED"
echo "  depend only on their tier's allowance: $NTIER (kernel: EqAxiom.bisimulation_is_eq; float: $NPRIM distinct PrimFloat/PrimInt63 primitive(s))"
echo "  carry a named exception from $POLICY: $NEXC (GAP-6422)"
if [ "$NBAD" -ne 0 ]; then
  echo "FAIL: $NBAD axiom-policy violation(s) above, over $NTHM scanned theorems." >&2
  exit 1
fi
if [ $((NCLOSED + NTIER + NEXC)) -ne "$NTHM" ]; then
  echo "FAIL: $NCLOSED closed + $NTIER tier + $NEXC exception != $NTHM scanned; a theorem fell through the judge." >&2
  exit 1
fi
echo "  OK: all $NTHM theorems depend only on axioms their module's tier or a named exception allows."

# The areas this tree holds, derived (the public repository holds no certified-execution module
# while those are held, and a line naming an area the tree does not hold would be false there).
NCERTMOD="$(awk '$1 == "module" && ($3 == "certified" || $3 == "float") { n++ } END { print n + 0 }' "$POLICY")"
if [ "$NCERTMOD" -gt 0 ]; then
  AREAS="kernel + certified-execution"
else
  AREAS="kernel"
fi

echo "==> Gate 2: $AREAS source is admit-free and axiom-free; lambda_intent is admit-free"

# Scan kernel .v files (top-level theories/, NOT lambda_intent/). Match the real
# Coq forms: the `Admitted` keyword, the `admit`/`give_up` tactics (followed by
# `.` or `;`), and top-of-line `Axiom`/`Parameter` declarations. This is a
# guard, not a parser, but these forms don't occur in prose the way the bare
# word "admit" does. Scans every top-level theories/*.v (kernel AND TierA*
# certified-execution); lambda_intent/ is a separate research artifact, not
# under the theories/*.v glob.
KERNEL_FILES="$(ls theories/*.v)"
NSCAN="$(printf '%s\n' $KERNEL_FILES | grep -c . || true)"

bad="$(grep -nE '(^|[^A-Za-z_])(admit|give_up)[.;]|(^|[^A-Za-z_])Admitted[.]|^[[:space:]]*Axiom[[:space:]]|^[[:space:]]*Parameter[[:space:]]' \
     $KERNEL_FILES 2>/dev/null || true)"

if [ -n "$bad" ]; then
  echo "FAIL: modules contain admit/Admitted/Axiom/Parameter:" >&2
  echo "$bad" >&2
  exit 1
fi
echo "  OK: no admit/Admitted/Axiom/Parameter in $NSCAN scanned module(s) ($AREAS)."

# The lambda^intent calculus is not axiom-gated (it states its disclosed oracle axioms in its own
# sources), but no proof in it may be admitted either, so "0 admitted" holds for the whole
# repository by a scan rather than by an exclusion (lane L2724). The files are derived from the
# tree, never listed.
LAMBDA_FILES="$(find theories -path 'theories/lambda_intent*' -name '*.v' | sort)"
NLSCAN="$(printf '%s\n' $LAMBDA_FILES | grep -c . || true)"
lbad="$(grep -nE '(^|[^A-Za-z_])(admit|give_up)[.;]|(^|[^A-Za-z_])Admitted[.]' $LAMBDA_FILES 2>/dev/null || true)"
if [ -n "$lbad" ]; then
  echo "FAIL: lambda^intent modules contain admit/Admitted:" >&2
  echo "$lbad" >&2
  exit 1
fi
echo "  OK: no admit/Admitted in $NLSCAN lambda^intent module(s) either."

# --- Gate 2b: coqchk re-checks EVERY compiled module (GAP-11146) --------------------------------
# coqchk is the second, smaller kernel: it re-type-checks the compiled .vo files without trusting
# coqc. The population is every module _CoqProject builds (the top-level theories AND the
# lambda_intent research calculus), derived here from the build's own list, never named by hand.
# coqchk missing is a FAILED build, not a skipped check, and a refusal is a FAILED build.
grep -E '^theories/.+\.v$' _CoqProject \
  | sed -e 's|^theories/|MashinGov.|' -e 's|\.v$||' -e 's|/|.|g' | sort -u >"$WORK/chk_modules"
NCHK="$(grep -c . "$WORK/chk_modules" || true)"
echo "==> Gate 2b: coqchk re-checks every module the build compiles ($NCHK modules, from _CoqProject)"
if [ "$NCHK" -eq 0 ]; then
  echo "FAIL: the coqchk population is EMPTY; an empty scan is not a clean one." >&2
  exit 1
fi
if [ -z "${COQCHK:-}" ] || [ ! -x "$COQCHK" ]; then
  echo "FAIL: coqchk not found beside coqc ($COQC). It ships with Rocq 8.19: run this gate as" >&2
  echo "      opam exec --switch=coq-8.19 -- make verify   (or: opam install --switch=coq-8.19 coq.8.19.2)" >&2
  exit 1
fi
CHKOUT="$WORK/coqchk.out"
# shellcheck disable=SC2046
if "$COQCHK" -silent -R theories MashinGov $(cat "$WORK/chk_modules") >"$CHKOUT" 2>&1; then
  echo "  OK: coqchk validated all $NCHK modules."
else
  rc=$?
  echo "FAIL: coqchk refused (exit $rc) over the $NCHK modules; its output:" >&2
  tail -40 "$CHKOUT" >&2
  exit 1
fi

echo "==> Gate 3: every theorem CLAIMS.md names exists in this tree, at the tier the claim states"
./check_claims.sh

echo "==> Gate 4: every count in the documents is the derived one"
./derived_counts.sh --check

echo "==> Gate 5: REPRODUCE.md is the rendering of its template and of fields derived from their authorities"
python3 ./reproduce_page.py --check

echo "ALL GATES PASSED ($AREAS)."
