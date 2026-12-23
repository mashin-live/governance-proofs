#!/usr/bin/env bash
#
# check_claims.sh -- Gate 3 of `make verify`: every claim in CLAIMS.md points at something real.
#
# CLAIMS.md is the skeptic's index: each row names a module and the theorem(s) that back a public
# claim, and the tier the claim may be stated at. A row that names a theorem this repository does
# not contain is a claim with nothing behind it. So, for every claim row (a table row whose second
# column is a single backticked module name):
#
#   1. the module is one `_CoqProject` builds (a top-level theories/<Module>.v);
#   2. every backticked theorem in the third column is in that module's derived population
#      (./theorem_population.sh, the same set Gate 1 runs Print Assumptions on);
#   3. the row's tier agrees with the module's tier in axiom_policy.txt:
#        float              -> the row says "proven-modulo-PrimFloat"
#        kernel, certified  -> the row says "0-axiom"
#
# Prints how many rows, theorem citations and modules it checked. An empty scan fails: a CLAIMS.md
# whose table this parser cannot read must not look like a clean one.
#
# HELD ROWS. In the public repository the certified-execution modules are held (public_scope.txt,
# ruling proof-license-execution:1 (c)): their statements are public, their definitions are not.
# stage_public.py marks each claim row whose module is held as `Module` (held). Such a row is not
# read as a claim about this tree; it is counted and printed, and it is red if this tree DOES build
# the module (a held marker on a module that is here would hide a claim from the check).
set -euo pipefail
cd "$(dirname "$0")"

CLAIMS="CLAIMS.md"
POLICY="axiom_policy.txt"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

grep -E '^theories/[A-Za-z0-9_]+\.v$' _CoqProject | sed -e 's|^theories/||' -e 's|\.v$||' | sort -u >"$WORK/modules"
awk '$1 == "module" { print $2, $3 }' "$POLICY" >"$WORK/tiers"

# Claim rows: | claim | `Module` | `thm`, `thm2` | tier |
awk -F'|' -v heldfile="$WORK/held" '
  NF >= 6 {
    mod = $3; gsub(/^[[:space:]]+|[[:space:]]+$/, "", mod)
    held = 0
    if (mod ~ /^`[A-Za-z0-9_]+` \(held\)$/) { held = 1; sub(/ \(held\)$/, "", mod) }
    else if (mod !~ /^`[A-Za-z0-9_]+`$/) next
    gsub(/`/, "", mod)
    if (held) { printf("%d\t%s\n", FNR, mod) > heldfile; next }
    thms = $4; tier = $5
    gsub(/^[[:space:]]+|[[:space:]]+$/, "", tier)
    n = 0
    while (match(thms, /`[A-Za-z0-9_'"'"'.]+`/)) {
      t = substr(thms, RSTART + 1, RLENGTH - 2)
      thms = substr(thms, RSTART + RLENGTH)
      printf("%d\t%s\t%s\t%s\n", FNR, mod, t, tier)
      n++
    }
    if (n == 0) printf("%d\t%s\t-\t%s\n", FNR, mod, tier)
  }
' "$CLAIMS" >"$WORK/rows"
touch "$WORK/held"

NROWS="$(cut -f1 "$WORK/rows" | sort -u | grep -c . || true)"
NCITE="$(awk -F'\t' '$3 != "-"' "$WORK/rows" | grep -c . || true)"
if [ "$NROWS" -eq 0 ] || [ "$NCITE" -eq 0 ]; then
  echo "FAIL: read $NROWS claim row(s) and $NCITE theorem citation(s) from $CLAIMS; an empty scan is not a clean one." >&2
  exit 1
fi

bad=0
cut -f2 "$WORK/rows" | sort -u >"$WORK/cited_modules"
NMOD="$(grep -c . "$WORK/cited_modules" || true)"
while IFS= read -r m; do
  if ! grep -qx "$m" "$WORK/modules"; then
    echo "  UNKNOWN MODULE: $CLAIMS cites $m, which _CoqProject does not build" >&2
    bad=$((bad + 1))
    continue
  fi
  ./theorem_population.sh "theories/$m.v" >"$WORK/pop.$m"
done <"$WORK/cited_modules"

while IFS=$'\t' read -r line m t tier; do
  [ -f "$WORK/pop.$m" ] || continue
  if [ "$t" = "-" ]; then
    echo "  NO THEOREM: $CLAIMS:$line cites module $m but names no theorem" >&2
    bad=$((bad + 1))
  elif ! grep -qE "^MashinGov\.$m(\.[A-Za-z0-9_']+)*\.$t\$" "$WORK/pop.$m"; then
    echo "  MISSING THEOREM: $CLAIMS:$line cites $m.$t, which is not a theorem in theories/$m.v" >&2
    bad=$((bad + 1))
  fi
  # 4. The row's wording matches what THIS theorem depends on, read from the axiom register in
  #    axiom_policy.txt (load-bearing-theorem-set:1; Gate 1 holds the register equal to Coq's
  #    Print Assumptions): plain "0-axiom" means closed (no register row), "0-axiom¹" means at
  #    most the footnoted EqAxiom.bisimulation_is_eq, "proven-modulo-PrimFloat" means at most
  #    PrimFloat/PrimInt63 primitives.
  if [ "$t" != "-" ]; then
    q="$(grep -E "^MashinGov\.$m(\.[A-Za-z0-9_']+)*\.$t\$" "$WORK/pop.$m" | head -1 || true)"
    deps="$(awk -v q="$q" '$1 == "depends" && $2 == q { print $3 }' "$POLICY")"
    if [ -n "$q" ] && [ -n "$deps" ]; then
      case "$tier" in
        "0-axiom¹"*) allowed='^EqAxiom\.bisimulation_is_eq$' ;;
        "proven-modulo-PrimFloat"*) allowed='^(PrimFloat|PrimInt63)\.' ;;
        *) allowed='^$' ;;
      esac
      extra="$(printf '%s\n' "$deps" | tr ',' '\n' | grep -vE "$allowed" | tr '\n' ' ' || true)"
      if [ -n "$extra" ]; then
        echo "  WORDING MISMATCH: $CLAIMS:$line states '$tier' for $m.$t, which depends on: $extra(axiom register in $POLICY)" >&2
        bad=$((bad + 1))
      fi
    fi
  fi
  mt="$(awk -v m="$m" '$1 == m { print $2 }' "$WORK/tiers")"
  case "$mt" in
    float) want="proven-modulo-PrimFloat" ;;
    kernel | certified) want="0-axiom" ;;
    *) want="" ;;
  esac
  if [ -z "$want" ]; then
    echo "  UNTIERED MODULE: $CLAIMS:$line cites $m, which has no tier in $POLICY" >&2
    bad=$((bad + 1))
  elif [ "${tier#"$want"}" = "$tier" ]; then
    echo "  TIER MISMATCH: $CLAIMS:$line states '$tier' for $m, whose tier in $POLICY is '$mt' (expected '$want')" >&2
    bad=$((bad + 1))
  fi
done <"$WORK/rows"

NHELD="$(grep -c . "$WORK/held" || true)"
NHELDMOD="$(cut -f2 "$WORK/held" | sort -u | grep -c . || true)"
while IFS=$'\t' read -r line m; do
  if grep -qx "$m" "$WORK/modules"; then
    echo "  HELD ROW FOR A BUILT MODULE: $CLAIMS:$line marks $m (held), but _CoqProject builds it; drop the marker" >&2
    bad=$((bad + 1))
  fi
done <"$WORK/held"

if [ "$bad" -ne 0 ]; then
  echo "FAIL: $bad claim-map finding(s) above, over $NROWS claim rows / $NCITE theorem citations / $NMOD modules." >&2
  exit 1
fi
echo "  OK: $NROWS claim rows cite $NCITE theorems across $NMOD modules; every theorem exists in this tree and every row's tier matches $POLICY, and every cited theorem's wording matches its axiom register row."
if [ "$NHELD" -gt 0 ]; then
  echo "  held: $NHELD claim row(s) cite $NHELDMOD held module(s), not in this tree (their statements are public, their definitions held; REPRODUCE.md)."
fi
