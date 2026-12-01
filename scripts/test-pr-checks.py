#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Tests for the pull request title check and for ArkLib's use of PolyFun's writing checker.

PolyFun's `scripts/test-writing.py` tests the checker itself. These tests cover ArkLib's
command, `check-writing.py`, and ArkLib's settings in `check-writing.toml`.
"""

from __future__ import annotations

import importlib.util
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent


def load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


TITLE = load("check_pr_title", "check-pr-title.py")
WRITING = load("arklib_check_writing", "check-writing.py").checker()
# Tests that print GitHub output must not append to the job summary of the CI step that runs them.
os.environ.pop("GITHUB_STEP_SUMMARY", None)


def findings(text: str, path: str = "doc.md") -> list[str]:
    blocks = WRITING.file_blocks(path, text)
    return sorted({item.rule for item in WRITING.check_blocks(blocks)})


class TitleTests(unittest.TestCase):
    types = ["feat", "fix", "doc", "docs", "chore", "refactor"]

    def assertValid(self, title: str) -> None:
        self.assertEqual(TITLE.problems(title, self.types), [], title)

    def assertInvalid(self, title: str) -> None:
        self.assertNotEqual(TITLE.problems(title, self.types), [], title)

    def test_types_come_from_contributing(self) -> None:
        types = TITLE.allowed_types()
        self.assertIn("feat", types)
        self.assertIn("doc", types)
        self.assertIn("docs", types)

    def test_valid_titles(self) -> None:
        self.assertValid("feat: add the Johnson bound")
        self.assertValid("fix(hash): Poseidon2 round constants in the right order")
        self.assertValid("refactor(binius)!: remove the legacy folding API")
        self.assertValid("doc(contributing): describe `#print axioms` evidence")
        self.assertValid("docs: refresh the roadmap")

    def test_nonimperative_verbs_receive_advisory_feedback(self) -> None:
        for title in ["feat: added the FRI round", "feat(fri): adds the FRI round",
                      "fix: fixed a typo"]:
            with self.subTest(title=title):
                self.assertTrue(TITLE.warnings(title))
                with mock.patch("sys.stdout", io.StringIO()) as output:
                    self.assertEqual(TITLE.main(["check-pr-title.py", title]), 0)
                self.assertIn("imperative phrase or a noun phrase", output.getvalue())
                self.assertNotIn("has the correct format", output.getvalue())
        self.assertFalse(TITLE.warnings("feat: the FRI soundness theorem"))
        self.assertFalse(TITLE.warnings("docs: changes to the guide"))

    def test_invalid_titles(self) -> None:
        self.assertInvalid("Prove the subspace-design MCA bound")
        self.assertInvalid("unknown: refresh the roadmap")
        self.assertInvalid("feat(proximityGens) : lemmas 6.2 to 6.6")
        self.assertInvalid("feat: add the Johnson bound.")
        self.assertInvalid("feat:add the Johnson bound")
        self.assertInvalid("feat: ")
        self.assertInvalid("feat():  add a bound")

    def test_capitalized_subject_is_a_warning(self) -> None:
        self.assertValid("feat(proximityGens): Proof of Theorem 6.1")
        self.assertTrue(TITLE.warnings("feat(proximityGens): Proof of Theorem 6.1"))
        self.assertFalse(TITLE.warnings("feat(fri): FRI query soundness"))
        self.assertFalse(TITLE.warnings("fix(hash): Poseidon2 round constants"))

    def test_github_output_escapes_data(self) -> None:
        output = io.StringIO()
        with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": "true", "PR_TITLE": "bad %0A"}):
            with mock.patch("sys.stdout", output):
                self.assertEqual(TITLE.main(["check-pr-title.py"]), 0)
        self.assertIn("::warning title=Pull request title::", output.getvalue())
        self.assertNotIn("::error", output.getvalue())
        self.assertIn("%250A", output.getvalue())

    def test_invalid_title_is_advisory_by_default(self) -> None:
        with mock.patch("sys.stdout", io.StringIO()) as output:
            self.assertEqual(TITLE.main(["check-pr-title.py",
                                         "Prove native state-restoration knowledge soundness"]), 0)
        self.assertIn("Invalid pull request title", output.getvalue())

    def test_strict_title_check_fails_on_invalid_format(self) -> None:
        with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": "true"}):
            with mock.patch("sys.stdout", io.StringIO()) as output:
                self.assertEqual(TITLE.main(["check-pr-title.py", "--strict", "bad title"]), 1)
        self.assertIn("::error title=Pull request title::", output.getvalue())

    def test_strict_title_check_accepts_valid_format(self) -> None:
        with mock.patch("sys.stdout", io.StringIO()):
            self.assertEqual(TITLE.main(["check-pr-title.py", "--strict", "docs: explain the bounds"]), 0)

class WritingSettingsTests(unittest.TestCase):
    def test_the_checker_comes_from_the_pinned_copy_of_polyfun(self) -> None:
        self.assertEqual(Path(WRITING.__file__).resolve(),
                         (ROOT / ".lake" / "packages" / "PolyFun" / "scripts"
                          / "check-writing.py").resolve())

    def test_arklib_paths(self) -> None:
        self.assertEqual(WRITING.VOCABULARY, ROOT / "docs" / "wiki" / "writing-vocabulary.md")
        for path in ["ArkLib.lean", "docs/kb/_generated/index.md", "home_page/docs/a.md",
                     ".lake/packages/x/README.md"]:
            self.assertFalse(WRITING.checked_path(path), path)
        self.assertTrue(WRITING.checked_path("ArkLib/Data/A.lean"))
        for path in ["docs/wiki/page.md", "ArkLib/A.md"]:
            self.assertEqual(findings("The lemma is no longer needed.", path), ["C3"], path)
        self.assertEqual(findings("-- The lemma is no longer needed.\n", "ArkLib/A.lean"), ["C3"])
        for path in ["body.md", "docs/design/plan.md", "AGENTS.md"]:
            self.assertEqual(findings("The lemma is no longer needed.", path), [], path)

    def test_procedural_prose(self) -> None:
        words = " ".join(["word"] * 21) + "."
        self.assertEqual(findings(" ".join(["word"] * 25) + "."), [])
        self.assertEqual(findings("1. " + words), [])
        self.assertEqual(findings("- " + words), [])
        self.assertEqual(findings("- " + words, "AGENTS.md"), ["S1"])
        self.assertEqual(findings(words, "ArkLib/Data/AGENTS.md"), ["S1"])
        self.assertEqual(findings(words, "docs/skills/task.md"), ["S1"])
        self.assertEqual(findings("- [ ] " + words), ["S1"])
        self.assertNotIn("S1", findings("/-!\n1. " + words + "\n-/", "M.lean"))

    def test_the_command_runs_the_checker(self) -> None:
        result = subprocess.run([sys.executable, str(SCRIPTS / "check-writing.py"), "--stdin",
                                 "body"], input="We utilize text.\n", capture_output=True,
                                text=True, check=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("body:1: [W1]", result.stdout)

    def test_a_missing_copy_of_polyfun_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "scripts" / "check-writing.py").write_bytes(
                (SCRIPTS / "check-writing.py").read_bytes())
            (root / "lake-manifest.json").write_text('{"packages": []}')
            result = subprocess.run([sys.executable, str(root / "scripts" / "check-writing.py"),
                                     "--stdin", "body"], input="Text.\n", capture_output=True,
                                    text=True, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("lake env true", result.stderr)


if __name__ == "__main__":
    unittest.main()
