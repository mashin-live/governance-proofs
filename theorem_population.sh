#!/usr/bin/env bash
#
# theorem_population.sh -- derive the theorem population from the proof sources.
#
# The AUTHORITY for "which theorems exist" is the proof source itself, not a
# hand-written list. This script reads .v files and prints one fully qualified
# name per theorem:
#
#     MashinGov.<File>[.<Module>...].<name>
#
# "Theorem" means exactly what the published count means (coq/governance-proofs/
# CLAUDE.md, Makefile `count`): a declaration matching
#     ^\s*(Theorem|Lemma|Corollary|Proposition|Fact)<space>
# indented ones included (they live inside Sections), so the population printed
# here and the published theorem count are the same set.
#
# Comments `(* ... *)` (nested) and string literals are stripped first, so prose
# such as "Theorem 4.8 (Governed Interpretation)" inside a comment is not a
# theorem. `Module X.` ... `End X.` qualifies names; Sections do not (a section
# discharges its theorems at the enclosing module's level).
#
# Usage: ./theorem_population.sh theories/Foo.v theories/Bar.v ...
# Any name this prints that does not exist makes `Print Assumptions` fail to
# compile, so a parsing mistake here is loud, never a silent under-scan.
set -euo pipefail
[ "$#" -gt 0 ] || { echo "usage: $0 theories/Foo.v ..." >&2; exit 2; }

awk '
function flush_module_stack() { depth = 0 }

FNR == 1 {
  file = FILENAME
  sub(/^.*\//, "", file)
  sub(/\.v$/, "", file)
  flush_module_stack()
  incomment = 0
  instring = 0
}

{
  # --- strip nested comments and string literals, carrying state across lines
  line = $0
  out = ""
  i = 1
  n = length(line)
  while (i <= n) {
    c = substr(line, i, 1)
    two = substr(line, i, 2)
    if (instring) {
      if (c == "\"") {
        if (substr(line, i + 1, 1) == "\"") { i += 2; continue }  # "" escape
        instring = 0
      }
      i++
      continue
    }
    if (incomment > 0) {
      if (two == "(*") { incomment++; i += 2; continue }
      if (two == "*)") { incomment--; i += 2; out = out " "; continue }
      i++
      continue
    }
    if (two == "(*") { incomment++; i += 2; continue }
    if (c == "\"") { instring = 1; out = out " "; i++; continue }
    out = out c
    i++
  }

  # --- Module / Section nesting (one sentence per line in this tree)
  if (match(out, /^[[:space:]]*Module[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*[[:space:]]*\.[[:space:]]*$/)) {
    m = out
    sub(/^[[:space:]]*Module[[:space:]]+/, "", m)
    sub(/[[:space:]]*\..*$/, "", m)
    depth++
    kind[depth] = "M"; nm[depth] = m
    next
  }
  if (match(out, /^[[:space:]]*Module[[:space:]]+Type[[:space:]]/) || \
      match(out, /^[[:space:]]*Module[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*[[:space:]]*[(<:]/)) {
    # Module types and functors: their declarations are not closed constants,
    # so they cannot be `Print Assumptions`-ed. Fail loudly instead of guessing.
    printf("theorem_population.awk: unsupported module form in %s:%d: %s\n", FILENAME, FNR, $0) > "/dev/stderr"
    exit 3
  }
  if (match(out, /^[[:space:]]*Section[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*[[:space:]]*\./)) {
    s = out
    sub(/^[[:space:]]*Section[[:space:]]+/, "", s)
    sub(/[[:space:]]*\..*$/, "", s)
    depth++
    kind[depth] = "S"; nm[depth] = s
    next
  }
  if (match(out, /^[[:space:]]*End[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*[[:space:]]*\./)) {
    e = out
    sub(/^[[:space:]]*End[[:space:]]+/, "", e)
    sub(/[[:space:]]*\..*$/, "", e)
    if (depth == 0 || nm[depth] != e) {
      printf("theorem_population.awk: unbalanced End %s in %s:%d\n", e, FILENAME, FNR) > "/dev/stderr"
      exit 3
    }
    depth--
    next
  }

  # --- the theorem declarations
  if (match(out, /^[[:space:]]*(Theorem|Lemma|Corollary|Proposition|Fact)[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*/)) {
    t = substr(out, RSTART, RLENGTH)
    sub(/^[[:space:]]*(Theorem|Lemma|Corollary|Proposition|Fact)[[:space:]]+/, "", t)
    q = "MashinGov." file
    for (d = 1; d <= depth; d++) if (kind[d] == "M") q = q "." nm[d]
    print q "." t
  }
}

END {
  if (depth != 0) {
    printf("theorem_population.awk: %d unclosed Module/Section at end of input\n", depth) > "/dev/stderr"
    exit 3
  }
}
' "$@"
