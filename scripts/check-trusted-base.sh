#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath)
#
# check-trusted-base.sh: the prover's trusted base (PROOF-POLICY §8.4).
#
# The import cone of the graded root (scripts/proof-flags.sh, proof_agda_root)
# includes modules that Agda supplies, such as Agda.Primitive.  Some of them
# declare primitives by postulate, and --safe accepts them.  Such a postulate
# is admissible only if the receipt lists it by name with its binding, and the
# gate checks that exact list.  This script is that check:
#   1. run the standard's shared gate, scripts/check-agda-trusted-base.sh
#      (pinned by scripts/grade-receipt.sh, with its reader tools/agda-postulates
#      built from the same standards commit by `grade-receipt.sh --build-reader`).
#      It type-checks the root under the gate's own flags, reads the
#      postulates Agda itself reports for the cone (no lexical scan of Agda
#      source), refuses any postulate in a module under src/, and requires
#      the prover's postulates to be exactly the receipt's trusted base
#      (`grade-receipt.sh --trusted-base`, from proof_trusted_base).  Its
#      controls run in the standard; a live control runs here on every call;
#   2. require the Agda input set of the receipt to be exactly the
#      repository's part of the cone that gate reported.
# Any difference fails.  A prover pin bump that changes the list fails here
# until proof_trusted_base is updated and the receipt is earned again.
#
# Needs agda (the pinned version), the pinned standards files
# (scripts/grade-receipt.sh --fetch-reader) and the reader built from the same
# commit (scripts/grade-receipt.sh --build-reader; AGDA_POSTULATES overrides
# where it is found).
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LC_ALL=C
. scripts/proof-flags.sh
gate="${RECEIPT_STD_OVERRIDE:-_build/standards}/scripts/check-agda-trusted-base.sh"
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
[[ -f "$gate" ]] || { echo "ERROR: $gate is missing (run bash scripts/grade-receipt.sh --fetch-reader)" >&2; exit 1; }
std="${RECEIPT_STD_OVERRIDE:-_build/standards}"; [[ "$std" == /* ]] || std="$PWD/$std"
export AGDA_POSTULATES="${AGDA_POSTULATES:-$std/reader/bin/agda-postulates}"
[[ -x "$AGDA_POSTULATES" ]] || { echo "ERROR: the trusted-base reader $AGDA_POSTULATES is missing (run bash scripts/grade-receipt.sh --build-reader)" >&2; exit 1; }

# 1. The shared gate, on the list the receipt writes.  grade-receipt.sh checks
# the sha256 of every pinned standards file before it runs.
bash scripts/grade-receipt.sh --trusted-base > "$work/declared" \
  || { echo 'FAIL: grade-receipt.sh --trusted-base failed' >&2; exit 1; }
mapfile -t flags < <(proof_flags)
bash "$gate" --root "$(proof_agda_root)" --include src \
  --expect "$work/declared" --cone-out "$work/cone" -- "${flags[@]}"

# 2. The repository's part of the cone is the Agda input set of the receipt
# (PROOF-POLICY §8.5.1).  scripts/grade-receipt.sh computes it by a text scan
# of import statements; it must be exactly the set Agda reports.
while IFS= read -r m; do
  rel="src/${m//.//}.agda"
  [[ -f "$rel" ]] && printf '%s\n' "$rel"
done < "$work/cone" | LC_ALL=C sort > "$work/cone-repo"
bash scripts/grade-receipt.sh --inputs agda > "$work/cone-scan"
if ! diff -u "$work/cone-repo" "$work/cone-scan"; then
  echo 'FAIL: the Agda input set of scripts/grade-receipt.sh differs from the cone agda --dependency-graph reports' >&2
  exit 1
fi
echo "PASS: Agda input set ($(wc -l < "$work/cone-repo" | tr -d ' ') repository modules) equals the cone Agda reports"
