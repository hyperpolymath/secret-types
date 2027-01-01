#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The template implements the current Canon. An instance records its source
# release (rsr-template-repo#344). Verify that release's hashes as well.
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }
[[ $# == 2 ]] || die "Expected a repository deed and canon.lock"
here="$(cd "$(dirname "$0")" && pwd)"

# Use the repo's token reader so comments and quoted examples are inert.
# Require one top-level clause and one string per pin, even on a single line.
pin="$(bash "$here/deed-field.sh" --clause "$1" '' | awk '
  $0 == "(" { ++depth; head = 1; next }
  $0 == ")" { if (depth == 2) active = 0; --depth; next }
  head {
    head = 0
    if (depth == 2 && $0 == "Acanon") { ++clauses; active = 1 }
    next
  }
  active && depth == 2 && $0 == "A:proposed-by" { bad = 1 }
  active && depth == 2 && /^A:(version|criteria-sha256|gates-sha256)$/ {
    k = substr($0, 3)
    if (++seen[k] != 1 || getline <= 0 || !/^S/) bad = 1
    val[k] = substr($0, 2)
  }
  END {
    if (bad || clauses != 1 || depth != 0) exit 1
    print val["version"], val["criteria-sha256"], val["gates-sha256"]
  }')" || die "Expected one unambiguous Canon clause without a pending proposal"

# Read only [canon] and the two named records in [canon.artifacts].
# Do not borrow a missing hash from the following record.
current="$(awk '
  { sub(/#.*/, "") }
  /^\[/ { section = $1; key = ""; next }
  section == "[canon]" && /^version[[:space:]]*=/ {
    if (++versions != 1) bad = 1
    split($0, v, "\""); version = v[2]
  }
  section == "[canon.artifacts]" {
    if (/^[[:alnum:]_-]+[[:space:]]*=/) {
      key = $0; sub(/[[:space:]]*=.*/, "", key)
      if ((key == "criteria" || key == "gates") && ++seen[key] != 1) bad = 1
    }
    if (key == "criteria" || key == "gates") {
      if (match($0, /sha256[[:space:]]*=[[:space:]]*"/)) {
        if (key in hash) bad = 1
        tail = substr($0, RSTART + RLENGTH)
        sub(/".*/, "", tail); hash[key] = tail
      }
      if (/}/) key = ""
    }
  }
  END {
    if (bad) exit 1
    print version, hash["criteria"], hash["gates"]
  }' "$2")" || die "Unreadable or ambiguous canon.lock"
identity='^[0-9]+\.[0-9]+\.[0-9]+ [0-9a-f]{64} [0-9a-f]{64}$'
[[ $pin =~ $identity && $current =~ $identity ]] || die "Malformed Canon version or SHA-256"
if [[ $pin == "$current" ]]; then
  echo "The deed matches the version and both hashes on standards/main."
  exit 0
fi

# Signed stable publication metadatastician/standards#1791, commit
# 42b08391969d4eb8eeec1d1b9e1745b8783186db. Both artefacts were rehashed.
criteria=6a5aa8857bd0d0d58ef48827938ca17c251b6b854dacf59d306388d61694d82a
gates=5c510bba025be718deebb12d0333bfe7db2da43c66578b728b1a334df65290b1
read -r latest _ <<<"$current"
if [[ ${GITHUB_REPOSITORY_ID:-} == 1390526455 && $pin == "2.1.5 $criteria $gates" ]] &&
   [[ $latest != 2.1.5 ]] && printf '%s\n' 2.1.5 "$latest" | sort -V -C; then
  echo "::notice::Verified Secret Types provenance at Canon 2.1.5. Standards main is at $latest."
  exit 0
fi
die "The Canon pin matches neither standards/main nor the verified source of this repository"
