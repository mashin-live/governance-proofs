#!/usr/bin/env bash
# check_extraction_stamp.sh -- does the extraction from THESE proofs produce the code the shipped
# kernel was built from? (ruling extracted-kernel-public-scope:1 (c), 2026-11-29)
#
# The recipe, for a stranger with only this repository:
#   1. make            # builds every module; theories/Extraction.v runs `Separate Extraction`
#                      # with the directives in the file, writing OCaml into extracted/
#   2. ./check_extraction_stamp.sh
#
# EXTRACTION_STAMP.txt holds one `<sha256>  extracted/<file>` line per extracted source of a PUBLIC
# module (and the support modules it uses) that the
# shipped Kore kernel was built from (copied, at staging, from the release's own source stamp,
# apps/mashin_core/native/govern/kore_kernel_cli/artifact_sources.sha256 in mashin-core). No
# OCaml ships here: the generated files are produced by step 1 on the reader's machine.
#
# Each stamp line gets one verdict, printed by name:
#   MATCH       the public extraction wrote this file, byte-identical to what the kernel shipped
#   DIFFER      the public extraction wrote this file and its bytes are not the shipped ones
#   SHARED      the line carries `shared-with-held` (a support file, e.g. PeanoNat from the Coq
#               standard library, that a module not yet public also uses) and differs: Separate
#               Extraction writes only what this tree's callers use, so it is smaller here while
#               that module is held. Reported by name, not fatal; it becomes MATCH or DIFFER the
#               day the holding module is published.
#   MISSING     the extraction did not write this file at all (the stamp names only public modules
#               and the support modules they use, so a missing file is a broken recipe)
# Exit 1 when any line is DIFFER or MISSING (the shipped kernel was not built from the extraction these
# proofs produce), or when the stamp is absent or empty, or when no extraction output exists.
# Run in the private tree it compares extracted/ (the committed extraction) against the release
# stamp, which is the same question asked of the source the stamp was cut from.
set -euo pipefail
cd "$(dirname "$0")"

stamp=EXTRACTION_STAMP.txt
if [ ! -f "$stamp" ]; then
  release=../../apps/mashin_core/native/govern/kore_kernel_cli/artifact_sources.sha256
  if [ -f "$release" ]; then
    tmp=$(mktemp)
    trap 'rm -f "$tmp"' EXIT
    awk '$1 == "source" && $3 ~ /^coq\/governance-proofs\/extracted\// { sub("^coq/governance-proofs/", "", $3); print $2 "  " $3 }' "$release" > "$tmp"
    stamp=$tmp
  else
    echo "check_extraction_stamp: FAIL: no EXTRACTION_STAMP.txt and no release stamp to read" >&2
    exit 1
  fi
fi

if [ ! -d extracted ]; then
  echo "check_extraction_stamp: FAIL: no extracted/ directory; run \`make\` first (theories/Extraction.v writes it)" >&2
  exit 1
fi

sha() { shasum -a 256 "$1" | awk '{print $1}'; }

total=0; match=0; differ=0; missing=0; shared=0
differ_names=""; missing_names=""; shared_names=""
while read -r digest path note; do
  case "$digest" in ''|'#'*) continue ;; esac
  total=$((total + 1))
  if [ -f "$path" ]; then
    if [ "$(sha "$path")" = "$digest" ]; then
      match=$((match + 1))
    elif [ "${note:-}" = "shared-with-held" ]; then
      shared=$((shared + 1)); shared_names="$shared_names ${path#extracted/}"
    else
      differ=$((differ + 1)); differ_names="$differ_names ${path#extracted/}"
    fi
  else
    missing=$((missing + 1)); missing_names="$missing_names ${path#extracted/}"
  fi
done < "$stamp"

if [ "$total" -eq 0 ]; then
  echo "check_extraction_stamp: FAIL: the stamp names no extracted file (an empty stamp is not a clean one)" >&2
  exit 1
fi

echo "extraction stamp: $total shipped extracted file(s) scanned | $match MATCH | $differ DIFFER | $shared SHARED | $missing MISSING"
[ -n "$shared_names" ] && echo "  SHARED (support file smaller here while its held caller is out):$shared_names"
if [ "$differ" -gt 0 ] || [ "$missing" -gt 0 ]; then
  [ -n "$differ_names" ] && echo "  DIFFER:$differ_names" >&2
  [ -n "$missing_names" ] && echo "  MISSING:$missing_names" >&2
  echo "check_extraction_stamp: FAIL: $differ file(s) differ from the shipped kernel's sources and $missing were not written by the extraction" >&2
  exit 1
fi
echo "check_extraction_stamp: OK: every file this tree's extraction writes that the shipped kernel names is byte-identical, SHARED lines excepted by name"
