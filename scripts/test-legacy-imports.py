#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Exercise check-legacy-imports.py in temporary Git repositories."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().with_name("check-legacy-imports.py")
LEGACY = "import ArkLib.OracleReduction.Basic\n"


class LegacyImportsTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        self.git("init", "-q", "--template=")
        scripts = self.root / "scripts"
        scripts.mkdir()
        self.checker = shutil.copy(SCRIPT, scripts)
        self.allowlist = scripts / "legacy_import_allowlist.txt"
        self.allowlist.write_text("", encoding="utf-8")

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.root, env=self.env, check=True)

    def track(self, path: str, source: str) -> None:
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source, encoding="utf-8")
        self.git("add", "--", path)

    def check(self, expected: int, *args: str) -> str:
        result = subprocess.run([sys.executable, self.checker, *args], cwd=self.root,
                                env=self.env, text=True, capture_output=True)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, expected, output)
        return output

    def test_reports_every_new_importer(self) -> None:
        files = {
            "Plain.lean": LEGACY,
            "ArkLib/Public.lean": "module\npublic " + LEGACY,
            "ArkLibTest/Meta.lean": "module\nmeta " + LEGACY,
            "scripts/Multiple.lean": "module\nimport Init public meta " + LEGACY,
            "OneLine.lean": "module prelude public import ArkLib.OracleReduction.Basic\n",
            "Modifiers.lean": "module\npublic /- note -/\nmeta " + LEGACY,
            "Commands.lean": "import Init import\n  ArkLib.OracleReduction.Basic\n",
            "SameLine.lean": "import Init import ArkLib.OracleReduction.Basic\n",
            "Split.lean": "import /- note -/\n  ArkLib.OracleReduction.Basic\n",
            "Quoted.lean": "module\nimport all ArkLib.«OracleReduction».Basic\n",
            "BothQuoted.lean": "import «ArkLib».«OracleReduction».Basic\n",
            "Adjacent.lean": "module\npublic import«ArkLib».OracleReduction.Basic\n",
            "All.lean": "module\nimport all«ArkLib».OracleReduction.Basic\n",
        }
        for path, source in files.items():
            self.track(path, source)
        lines = self.check(1).splitlines()
        for path in files:
            self.assertIn(f"{path}: new legacy importer", lines)
        output = "\n".join(lines)
        self.assertEqual(output.count("ArkLib/Interactive/"), 1)
        self.assertIn("ROADMAP.md", output)

    def test_comment_boundaries(self) -> None:
        comments = {
            "Separator.lean": "-- overview\u2028more text\n",
            "CarriageReturn.lean": "-- overview\rmore text\r\n",
            "Short.lean": "/-/-/\n",
            "Nested.lean": "/- Outer /- nested -/ comment -/\n",
        }
        for path, comment in comments.items():
            self.track(path, comment + "module\npublic " + LEGACY)
        lines = self.check(1).splitlines()
        for path in comments:
            self.assertIn(f"{path}: new legacy importer", lines)

    def test_doc_comments_end_the_header(self) -> None:
        tokens = runpy.run_path(str(SCRIPT))["header_tokens"]
        for doc in ("/-- Definition. -/", "/-! Module notes. -/"):
            source = f"import Init\n{doc}\ndef exampleValue := 0\n"
            self.assertEqual(list(tokens(source)), ["import", "Init"])

    def test_namespace_after_import(self) -> None:
        self.track("Namespace.lean", """module
import Init namespace ArkLib.OracleReduction.Example
end ArkLib.OracleReduction.Example
""")
        self.check(0)

    def test_root_module(self) -> None:
        self.track("ArkLib/OracleReduction.lean", "module\n")
        self.track("Root.lean", "import ArkLib.OracleReduction\n")
        self.assertIn("Root.lean", self.check(1))

    def test_exempt_and_untracked_files(self) -> None:
        self.track("ArkLib/OracleReduction/A.lean", LEGACY)
        self.track("ArkLibTest/OracleReduction/B.lean", LEGACY)
        (self.root / "Untracked.lean").write_text(LEGACY, encoding="utf-8")
        self.check(0)

    def test_similar_names_and_comments(self) -> None:
        self.track("ArkLib/OracleReductionX/A.lean", """module
/- Outer /- inner -/
import ArkLib.OracleReduction.Basic
-/
import ArkLib.OracleReductionX
import ArkLib.OracleReduction₁
import ArkLib.«OracleReduction.Basic»
import «ArkLib.OracleReduction».Basic
import Foo.«Bar ArkLib.OracleReduction.A»
public import Other.ArkLib.OracleReduction -- ArkLib.OracleReduction.A
import Init /- ArkLib.OracleReduction.Basic -/
""")
        self.check(0)

    def test_quoted_component_does_not_start_a_comment(self) -> None:
        self.track("After.lean", "import Foo.«/-»\n" + LEGACY)
        self.assertIn("After.lean", self.check(1))

    def test_stale_entry_fails_until_pruned(self) -> None:
        self.track("Ported.lean", "import ArkLib.Interactive.Execution\n")
        self.allowlist.write_text("Ported.lean\n", encoding="utf-8")
        self.assertIn("Ported.lean", self.check(1))
        self.check(0, "--prune")
        self.assertEqual(self.allowlist.read_text(encoding="utf-8"), "")

    def test_prune_removes_only_stale_entries(self) -> None:
        self.track("Deleted.lean", LEGACY)
        (self.root / "Deleted.lean").unlink()
        self.track("Kept.lean", LEGACY)
        self.track("New.lean", LEGACY)
        kept = "# Existing importers\nKept.lean # still in use\n"
        initial = kept + "Deleted.lean\n"
        self.allowlist.write_text(initial, encoding="utf-8")
        lines = self.check(1).splitlines()
        self.assertIn("Deleted.lean: stale entry in legacy_import_allowlist.txt", lines)
        self.assertIn("New.lean: new legacy importer", lines)
        self.assertEqual(self.allowlist.read_text(encoding="utf-8"), initial)
        self.assertIn("New.lean", self.check(1, "--prune"))
        self.assertEqual(self.allowlist.read_text(encoding="utf-8"), kept)
        (self.root / "New.lean").write_text("", encoding="utf-8")
        self.check(0)


if __name__ == "__main__":
    unittest.main()
