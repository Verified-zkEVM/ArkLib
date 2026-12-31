#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject new direct imports of the legacy layer and stale allowlist entries."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ALLOWLIST = ROOT / "scripts/legacy_import_allowlist.txt"
EXEMPT = ("ArkLib/OracleReduction/", "ArkLibTest/OracleReduction/")
# Quoted components of a Lean identifier can contain spaces and comment delimiters.
TOKEN = re.compile(r"--|/-|(?:«[^»]*»|(?!/-|--)[^\s«])+")
BLOCK = re.compile(r"/-|-/")
LEGACY_MODULE = re.compile(r"(?:ArkLib|«ArkLib»)\.(?:OracleReduction|«OracleReduction»)(?:\.|$)")


def imports_legacy(source: str) -> bool:
    """Scan header commands until the first declaration, skipping nested comments."""
    depth = 0
    pending_import = False
    for line in source.splitlines():
        # After the first module, accept further modules on the same line.
        reading_modules = pending_import
        start = 0
        while match := (BLOCK if depth else TOKEN).search(line, start):
            start = match.end()
            token = match[0]
            if token == "/-":
                depth += 1
            elif depth:
                depth -= 1
            elif token == "--":
                break
            elif token in {"module", "prelude", "public", "meta"}:
                continue
            elif token == "import":
                pending_import = reading_modules = True
            elif not reading_modules:
                return False
            elif token != "all":
                if LEGACY_MODULE.match(token):
                    return True
                pending_import = False
    return False


def importers() -> set[str]:
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT)
    result = set()
    for path in paths.decode().split("\0"):
        if not path or path.startswith(EXEMPT):
            continue
        try:
            source = (ROOT / path).read_text(encoding="utf-8-sig")
        except FileNotFoundError:  # Git still lists unstaged deletions.
            continue
        if "OracleReduction" in source and imports_legacy(source):
            result.add(path)
    return result


def entry(line: str) -> str:
    return line.partition("#")[0].strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prune", action="store_true", help="Remove only stale entries.")
    args = parser.parse_args()

    lines = ALLOWLIST.read_text(encoding="utf-8").splitlines(keepends=True)
    allowed = {entry(line) for line in lines} - {""}
    actual = importers()
    new = actual - allowed
    stale = allowed - actual
    if args.prune and stale:
        ALLOWLIST.write_text("".join(line for line in lines if entry(line) not in stale),
                             encoding="utf-8")
        print(f"Removed {len(stale)} stale entries from {ALLOWLIST.name}.")
        stale.clear()

    for path in sorted(new):
        print(f"{path}: new legacy importer", file=sys.stderr)
    if new:
        print("New code must use ArkLib/Interactive/. See ROADMAP.md.", file=sys.stderr)
    for path in sorted(stale):
        print(f"{path}: stale entry in {ALLOWLIST.name}", file=sys.stderr)
    if stale:
        print("Run scripts/check-legacy-imports.py --prune to remove them.", file=sys.stderr)
    if new or stale:
        return 1
    print(f"Legacy imports match the allowlist ({len(actual)} files).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
