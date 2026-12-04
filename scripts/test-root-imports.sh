#!/usr/bin/env bash

# Fixture test for scripts/GenerateRootImports.lean: build a small tracked `ArkLib/` tree in a
# temporary repository and compare the generated root with the expected public-import terminals.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
generator="$REPO_ROOT/scripts/GenerateRootImports.lean"
fixture="$(mktemp -d "${TMPDIR:-/tmp}/arklib-root-imports.XXXXXX")"
trap 'rm -rf "$fixture"' EXIT

cp "$REPO_ROOT/lean-toolchain" "$fixture/"
cd "$fixture"
git init -q

# A directory name long enough that `public import <module>` exceeds 100 characters.
long_dir="ArkLib/Interactive/ADirectoryNameLongEnoughToPushEveryImportOfItsModulesPastTheLimit"
long_mod="${long_dir//\//.}"
mkdir -p ArkLib/Data "$long_dir"

write() { printf '%b' "$2" > "$1"; }

# `Base` is publicly imported by `Chain` and `Leaf`, and `Chain` by `Top`. `Private` is imported
# only privately, so it stays a terminal. `Top`'s import of `Wrapped` is split over two lines and
# must still count as public.
write ArkLib/Data/Base.lean 'module\n'
write ArkLib/Data/Chain.lean 'module\n\npublic import ArkLib.Data.Base\n'
write ArkLib/Data/Private.lean 'module\n'
write ArkLib/Top.lean "module\n\npublic import ArkLib.Data.Chain\nimport ArkLib.Data.Private\n\
public import\n  $long_mod.Wrapped\n"
write "$long_dir/Wrapped.lean" 'module\n'
write "$long_dir/Leaf.lean" 'module\n\npublic import ArkLib.Data.Base\n'
git add ArkLib

# Terminals in `git ls-files` order; an import line over 100 characters wraps after the keyword.
expected="module

public import ArkLib.Data.Private
public import
  $long_mod.Leaf
public import ArkLib.Top"
actual="$(lean --run "$generator")"

if [[ "$actual" != "$expected" ]]; then
  echo "ERROR: GenerateRootImports.lean produced an unexpected root" >&2
  diff <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || true
  exit 1
fi

echo "Root-import generator fixture passed"
