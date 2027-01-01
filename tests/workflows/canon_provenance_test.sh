#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Offline controls for the live comparison, including the historical release.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
instance=1390526455
spine=1306804488
crit=6a5aa8857bd0d0d58ef48827938ca17c251b6b854dacf59d306388d61694d82a
gates=5c510bba025be718deebb12d0333bfe7db2da43c66578b728b1a334df65290b1
historical="(canon :version \"2.1.5\" :criteria-sha256 \"$crit\" :gates-sha256 \"$gates\")"
write_lock() {
  cat > "$tmp/lock" <<EOF
[canon]
version = "$1"
[canon.artifacts]
criteria = { path = "criteria",
             sha256 = "$2" }
gates = { path = "gates", sha256 = "$3" }
EOF
}
expect() {
  local label=$1 expected=$2 repo_id=$3 clause=$4 actual=fail
  printf '(repo-deed %s)\n' "$clause" > "$tmp/deed"
  if GITHUB_REPOSITORY_ID="$repo_id" bash scripts/check-canon-provenance.sh \
    "$tmp/deed" "$tmp/lock" > "$tmp/out" 2>&1; then
    actual=pass
  fi
  if [[ $actual != "$expected" ]]; then
    cat "$tmp/out" >&2
    echo "Failed case $label (expected $expected)" >&2
    exit 1
  fi
  echo "ok $label"
}
write_lock 2.1.5 "$crit" "$gates"
expect exact pass "$spine" "$historical"
write_lock 2.1.5 "$gates" "$crit"
expect changed_same_version fail "$instance" "$historical"
write_lock 2.0.9 "$crit" "$gates"
expect future fail "$instance" "$historical"
write_lock 2.10.0 "$gates" "$crit"
expect recorded_release pass "$instance" "$historical"
expect template fail "$spine" "$historical"
expect missing_identity fail "" "$historical"
expect different_instance fail "1234" "$historical"
expect unknown_old_version fail "$instance" "${historical/2.1.5/2.1.4}"
expect altered_criteria fail "$instance" "${historical/$crit/$gates}"
expect altered_gates fail "$instance" "${historical/$gates/$crit}"
expect duplicate_clause fail "$instance" "$historical $historical"
expect duplicate_key fail "$instance" "${historical%?} :version \"2.1.5\")"
expect proposed fail "$instance" "${historical%?} :proposed-by \"metadatastician/standards#123\")"
expect missing_clause fail "$instance" '(status :phase "test")'
write_lock 2.2.2 "" "$gates"
expect missing_criteria fail "$instance" "$historical"
write_lock 2.2.2 "$gates" "invalid"
expect malformed_lock fail "$instance" "$historical"
