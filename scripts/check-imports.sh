#!/usr/bin/env bash

# Check whether ArkLib.lean, both the working file and the staged copy, matches the generator's
# output for the tracked ArkLib/**/*.lean file set.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

echo "Checking if all imports are up to date..."

backup_file="$(mktemp "${TMPDIR:-/tmp}/ArkLib.lean.backup.XXXXXX")"
staged_file="$(mktemp "${TMPDIR:-/tmp}/ArkLib.lean.staged.XXXXXX")"
cp ArkLib.lean "$backup_file"

restore_original() {
  rm -f "$staged_file"
  if [[ -f "$backup_file" ]]; then
    mv "$backup_file" ArkLib.lean
  fi
}
trap restore_original EXIT

./scripts/update-lib.sh

# Compare the generated file with the working file, which may have unstaged edits, and with the
# index, which may hold a staged edit while the working file is canonical. `git diff` can skip an
# index entry marked assume-unchanged. The script therefore also compares the stage-0 blob byte for
# byte.
working_matches=true
if ! cmp -s "$backup_file" ArkLib.lean; then
  working_matches=false
fi
index_matches=true
if ! git diff --quiet -- ArkLib.lean; then
  index_matches=false
fi
if ! git show :ArkLib.lean >"$staged_file" 2>/dev/null || ! cmp -s "$staged_file" ArkLib.lean; then
  index_matches=false
fi

if $working_matches && $index_matches; then
  echo "✓ All imports are up to date!"
  exit 0
fi

echo "❌ Import file is out of date!"
if ! $working_matches; then
  echo "Differences between the working ArkLib.lean and the generator's output:"
  diff -u --label "ArkLib.lean (working file)" --label "ArkLib.lean (generated)" \
    "$backup_file" ArkLib.lean || true
fi
if ! $index_matches; then
  echo "Differences between the staged ArkLib.lean and the generator's output:"
  diff -u --label "ArkLib.lean (staged)" --label "ArkLib.lean (generated)" \
    "$staged_file" ArkLib.lean || true
fi
echo ""
echo "To fix this, run: ./scripts/update-lib.sh"
exit 1
