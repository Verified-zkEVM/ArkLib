#!/usr/bin/env bash

# Update ArkLib.lean with all imports.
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

echo "Updating ArkLib.lean with all tracked imports..."

tmp_file="$(mktemp "${TMPDIR:-/tmp}/arklib-imports.XXXXXX")"
cleanup() {
  rm -f "$tmp_file"
}
trap cleanup EXIT

# `ArkLib.lean` is itself a module, so it re-exports its contents with `public import`.
# See docs/wiki/module-system.md.
printf 'module\n\n' > "$tmp_file"

while IFS= read -r lean_path; do
  module_path="${lean_path%.lean}"
  module_path="${module_path//\//.}"
  if (( ${#module_path} + 14 > 100 )); then
    printf 'public import\n  %s\n' "$module_path" >> "$tmp_file"
  else
    printf 'public import %s\n' "$module_path" >> "$tmp_file"
  fi
done < <(git ls-files -- 'ArkLib/*.lean' | LC_ALL=C sort)

import_count="$(grep -c '^public import' "$tmp_file")"

# Like `Mathlib.lean`, which Mathlib's `longFile` linter skips by module name, the umbrella has
# no length limit. `lake exe lint-style` and the build plugin accept this exact final command in
# `ArkLib.lean` only; `scripts/check-imports.sh` pins the whole file to this output.
printf '\n%s\n%s\n' \
  '-- Like `Mathlib.lean`, this umbrella imports every module and has no length limit.' \
  'set_option linter.style.longFile 0' >> "$tmp_file"

mv "$tmp_file" ArkLib.lean
trap - EXIT

echo "✓ ArkLib.lean updated with ${import_count} imports"
