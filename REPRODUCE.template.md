# Reproduce the proofs

This page takes you from a machine with nothing installed to the verdict on this repository's
proofs. Every command is meant to be pasted as written, and every line it should print is shown.
The page is generated: every hash, count, version and date on it is derived from the tree it
describes, and `make verify` refuses the page if any of them is stale or was typed by hand.

## 1. What this reproduces, and what it does not

**In full, on your machine:** the governance kernel ({{kernel_modules}} modules, every theorem
checked by `Print Assumptions` against the axiom policy, nothing admitted) and the lambda^intent
calculus ({{nexcl}} modules, a separate research calculus outside the axiom gate). `make verify`
rebuilds all of them from source, re-checks every one of them with `coqchk`, and holds every
claim in [CLAIMS.md](CLAIMS.md) to a theorem that exists.

**The certified-execution tranche, without its definitions:** the {{held_cert_modules}} modules
that specify the compute evaluator are held from this repository (this tree builds
{{cert_modules_here}} of them). Their definitions are shown to named reviewers under agreement. What is public,
and on this page, is everything that can be checked without them: their statements (the rows of
[CLAIMS.md](CLAIMS.md) marked `(held)`, with the theorem each row names), the axiom register row
of each of their theorems that depends on an axiom ({{held_cert_theorems}} theorems in all; section 5), the
digests of the reference built from them and of the shipped artifacts, and the results of the
batteries that hold the shipped evaluator to that reference.

A further {{held_other_modules}} kernel modules are held for now, each for a reason recorded beside
its hold, and are not described here.

## 2. Setup

The toolchain is opam, Rocq (Coq) and three libraries, exactly as the README's setup:

```bash
{{setup_block}}
```

The package's declared dependencies (`coq-governance-proofs.opam`), which the switch above meets:

```
{{opam_depends}}
```

The gates are bash, awk and Python 3 (standard library only); Gate 5 runs `python3`.

## 3. Clone, confirm the tree, verify

```bash
git clone {{repo_url}}
cd {{repo_dir}}
git checkout <the commit your release note names>
python3 ./reproduce_page.py --digest
```

The last command prints the content digest of the tree you checked out. It must be:

```
{{tree_digest}}
```

That value is a sha256 over every file of the tree except this page ({{tree_files}} files, each
as `shasum -a 256` prints it, sorted by path), so it is the same in every clone of the same
content, whatever the commit's metadata. Then build and check:

```bash
eval $(opam env --switch={{opam_switch}})
make verify 2>&1 | tee verify.log
python3 ./reproduce_page.py --against verify.log
```

`make verify` compiles every module (the long part), then runs the gates. A clean run ends with
these lines (`...` stands for lines that only Coq can count, such as how many theorems are closed):

<!-- expected-make-verify -->
```
==> Gate 1: axiom dependency of EVERY theorem (Print Assumptions over the derived population)
  axiom register: {{nbank}} of {{nthm}} theorems depend on an axiom; all {{nbank}} are named in axiom_policy.txt with a reason per axiom
  scanned: {{nthm}} theorems across {{nmod}} modules (derived: _CoqProject -> theorem_population.sh; {{nexcl}} lambda_intent module(s) excluded as the research calculus)
...
  OK: all {{nthm}} theorems depend only on axioms their module's tier or a named exception allows.
==> Gate 2: {{areas}} source is admit-free and axiom-free; lambda_intent is admit-free
  OK: no admit/Admitted/Axiom/Parameter in {{nscan}} scanned module(s) ({{areas}}).
  OK: no admit/Admitted in {{nlscan}} lambda^intent module(s) either.
==> Gate 2b: coqchk re-checks every module the build compiles ({{nchk}} modules, from _CoqProject)
  OK: coqchk validated all {{nchk}} modules.
==> Gate 3: every theorem CLAIMS.md names exists in this tree, at the tier the claim states
{{claims_line}}
==> Gate 4: every count in the documents is the derived one
{{counts_check_line}}
==> Gate 5: REPRODUCE.md is the rendering of its template and of fields derived from their authorities
{{gate5_line}}
ALL GATES PASSED ({{areas}}).
==> derived counts
{{derived_counts}}
```

The last command above holds your run to this block mechanically: it fails, naming the line, if
any expected line is missing from `verify.log`.

## 4. Checks you can run beside it

Each of these reads the tree directly and does not depend on `make verify` having passed.

**coqchk alone.** After the build, re-check every module the build compiles with the independent
checker (the same {{nchk}} modules Gate 2b checks, derived from `_CoqProject`):

```bash
coqchk -silent -R theories MashinGov $(grep -E '^theories/.+\.v$' _CoqProject | sed -e 's|^theories/|MashinGov.|' -e 's|\.v$||' -e 's|/|.|g')
```

With `-silent` it prints nothing when every module checks; its exit status is the verdict (0).

**The axiom register.** Every theorem that depends on any axiom is named, with its axioms, in
`axiom_policy.txt`; Gate 1 holds that list equal to what Coq reports, in both directions:

```bash
grep -c '^depends ' axiom_policy.txt
```

prints `{{nbank}}`.

**The claim map.** Every claim row names a theorem that exists, at the tier it states:

```bash
./check_claims.sh
```

```
{{claims_line}}
```

**The forbidden words.** The scan Gate 2 runs, by hand; it must print nothing:

```bash
grep -nE '{{admit_regex}}' theories/*.v
```

**The digest without this script.** The same value as `--digest`, from git and shasum alone:

```bash
git ls-files | grep -vx REPRODUCE.md | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256
```

prints `{{tree_digest}}  -`.

## 5. The shipped artifacts and the held tranche

These digests tie the proofs to what the product runs. The product repository holds each one:

| Artifact | How it relates to the proofs | sha256 |
|---|---|---|
| Kore WASI kernel | the governance kernel, extracted from the kernel proofs (the modules here and the held kernel modules) and compiled to WASI | `{{kernel_wasi_sha256}}` |
| certified reference | the certified-execution tranche, extracted and compiled to WASI | `{{reference_wasm_sha256}}` |
| `mashin_code.wasm` | the compute evaluator the product ships, held to the extracted evaluator by the full differential below (sources digest `{{code_wasm_source_sha256}}`) | `{{code_wasm_sha256}}` |

A sources digest is a sha256 over the files the artifact is built from, written by the build. In
the product repository `mix mashin.release.verify_repro` rebuilds every artifact whose
reproducibility is gated ({{gated_artifacts}} of them) from source into a clean directory and
compares the bytes with the shipped copies; a clean run prints `Summary: {{gated_artifacts}}/{{gated_artifacts}} gated artifacts
byte-identical`. With the mashin app installed you can hash the `mashin_code.wasm` it carries and
compare it with the table.

The batteries, as their result files in the product repository record them:

| Battery | What it compares | Result rows | Recorded result |
|---|---|---|---|
| full differential (`full_battery_result.tsv`) | the extracted evaluator against the shipped evaluator, case by case | {{full_battery_rows}} methods | {{full_battery_totals}} |
| reference battery (`reference_battery_result.tsv`, battery digest `{{reference_battery_sha256}}`) | the WASI reference above against the native extraction | {{reference_battery_rows}} methods | identical on {{reference_native_identical}} cases |
| CORE-MATH kernels (`coremath_battery_result.tsv`) | the transcribed CORE-MATH kernels against the C library, by bits, in three builds | {{coremath_battery_rows}} functions | {{coremath_battery_inputs}} inputs, {{coremath_battery_diverge}} divergences |

The axiom register rows of the held tranche: {{held_cert_register_count}} of its theorems depend
on an axiom, and every axiom they name belongs to {{held_cert_axiom_families}} (what these are,
and why they are not propositional axioms, is in [CLAIMS.md](CLAIMS.md)):

```
{{held_cert_register_rows}}
```

## 6. The verification statement

For the governance kernel in this repository:

> **{{rung0_statement}}**

Rendered on {{rendered_on}}. The commit named, `{{source_commit}}`, is the source commit of the
mashin-core tree this repository is staged from. The public repository's own commit exists only once the tree is
published, so this page keys on two values: that source commit, and the content digest
`{{tree_digest}}` of section 3, which you compute yourself in your clone.

## 7. When your run disagrees

Open an issue at {{issues_url}} with your `verify.log`, the output of
`python3 ./reproduce_page.py --digest`, and your `coqc --version`. A run that disagrees with this
page is the report we most want to read.
