#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject Lean code in ArkLib that adds declarations without the kernel checking them.

This runs PolyFun's `check-kernel-bypass.py` on every `.lean` file that ArkLib tracks, from the
PolyFun revision that `lake-manifest.json` pins. A declaration added with `debug.skipKernelTC`
set, or through the kernel's unchecked entry points, depends on no axiom, so
`lake exe axiomsweep --check` reports it as clean. Run with `--help` for the options.
"""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent


def polyfun_scripts():
    """Import PolyFun's `polyfun_scripts.py` from ArkLib's copy of PolyFun."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    scripts = ROOT / manifest.get("packagesDir", ".lake/packages") / "PolyFun" / "scripts"
    if not (scripts / "polyfun_scripts.py").is_file():
        sys.exit(f"check-kernel-bypass.py: {scripts / 'polyfun_scripts.py'} does not exist. Run "
                 "`lake env true` to fetch the PolyFun revision that lake-manifest.json pins.")
    if str(scripts) not in sys.path:
        sys.path.insert(0, str(scripts))
    import polyfun_scripts
    return polyfun_scripts


if __name__ == "__main__":
    shared = polyfun_scripts()
    shared.run(lambda: shared.kernel_bypass_checker(ROOT).main(sys.argv, ROOT))
