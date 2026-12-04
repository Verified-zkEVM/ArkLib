#!/usr/bin/env bash

# Update ArkLib.lean with the terminal imports of the public import graph.
# This script only considers tracked files. New ArkLib/**/*.lean files must be staged first.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

if [[ ! -d "ArkLib" || ! -f "ArkLib.lean" ]]; then
  echo "ERROR: Run this script from inside the ArkLib repository." >&2
  exit 1
fi

untracked_lean_files=()
while IFS= read -r file; do
  if [[ -n "$file" ]]; then
    untracked_lean_files+=("$file")
  fi
done < <(git ls-files --others --exclude-standard -- 'ArkLib/*.lean')

if (( ${#untracked_lean_files[@]} > 0 )); then
  echo "ERROR: Untracked Lean files under ArkLib/ are not included in ArkLib.lean generation." >&2
  echo "Stage them first, then rerun this script:" >&2
  printf '  git add %q\n' "${untracked_lean_files[@]}" >&2
  exit 1
fi

echo "Updating ArkLib.lean with public-import terminals..."

tmp_file="$(mktemp "${TMPDIR:-/tmp}/arklib-imports.XXXXXX")"
cleanup() {
  rm -f "$tmp_file"
}
trap cleanup EXIT

# Lean parses wrapped imports and distinguishes `public import` from private imports.
# Keeping the public-import terminals re-exports every tracked module without a root
# line for each transitive dependency. The generator imports only Lean's core library, so it
# needs the toolchain from `lean-toolchain` but neither Lake nor the dependency packages.
lean --run scripts/GenerateRootImports.lean > "$tmp_file"

import_count="$(grep -c '^public import' "$tmp_file")"

mv "$tmp_file" ArkLib.lean
trap - EXIT

echo "✓ ArkLib.lean updated with ${import_count} terminal imports"
