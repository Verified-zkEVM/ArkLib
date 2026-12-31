#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject new direct imports of the legacy layer and stale allowlist entries."""

import argparse
from collections.abc import Iterator
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ALLOWLIST = ROOT / "scripts/legacy_import_allowlist.txt"
EXEMPT = ("ArkLib/OracleReduction/", "ArkLibTest/OracleReduction/")

# Lean 4.37, Init/Meta/Defs.lean: isIdFirst and isIdRest. Python's Unicode
# identifier classes differ from Lean's, including for Greek letters and subscripts.
FIRST = (
    r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
REST = FIRST + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
COMPONENT = rf"(?:«[^»]*»|[{FIRST}][{REST}]*)"
IDENT = re.compile(rf"{COMPONENT}(?:\.{COMPONENT})*")
BLOCK = re.compile(r"/-|-/")
KEYWORDS = {"module", "prelude", "public", "meta", "import", "all"}
# Ignore quotes on each component. A dot inside «…» is part of that component.
LEGACY_MODULE = re.compile(r"(?:ArkLib|«ArkLib»)\.(?:OracleReduction|«OracleReduction»)(?:\.|$)")


def header_tokens(source: str) -> Iterator[str]:
    """Read identifiers and keywords using Lean.Parser.whitespace and identFnAux."""
    source = source.replace("\r\n", "\n")
    pos = 0
    while pos < len(source):
        if source[pos] in " \n":
            pos += 1
        elif source.startswith("--", pos):
            pos = source.find("\n", pos + 2)
            if pos == -1:
                return
        elif source.startswith(("/--", "/-!"), pos):
            return
        elif source.startswith("/-", pos):
            # Lean consumes the third character when it rules out a doc comment.
            depth = 1
            for marker in BLOCK.finditer(source, pos + 3):
                depth += 1 if marker[0] == "/-" else -1
                if depth == 0:
                    pos = marker.end()
                    break
            else:
                return
        elif match := IDENT.match(source, pos):
            yield match[0]
            pos = match.end()
        else:
            return


def imports_legacy(source: str) -> bool:
    """Parse the prefix defined by Lean 4.37's Lean/Parser/Module/Syntax.lean."""
    tokens = header_tokens(source)
    token = next(tokens, None)
    if token == "module":
        token = next(tokens, None)
    if token == "prelude":
        token = next(tokens, None)

    while token is not None:
        if token == "public":
            token = next(tokens, None)
        if token == "meta":
            token = next(tokens, None)
        if token != "import":
            return False
        token = next(tokens, None)
        if token == "all":
            token = next(tokens, None)
        if token is None or token in KEYWORDS:
            return False
        if LEGACY_MODULE.match(token):
            return True
        token = next(tokens, None)
    return False


def importers() -> set[str]:
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT)
    result = set()
    for path in paths.decode().split("\0"):
        if not path or path.startswith(EXEMPT):
            continue
        try:
            source = (ROOT / path).read_bytes().decode("utf-8")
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
