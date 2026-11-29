#!/usr/bin/env python3
"""Test the build-log check with Lake's source diagnostic and replay formats."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-build-log.py"


class CheckBuildLog(unittest.TestCase):
    def run_check(self, log):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "build.log"
            path.write_text(log, encoding="utf-8")
            return subprocess.run(
                [sys.executable, "-I", str(SCRIPT), str(path)], capture_output=True, text=True
            )

    def test_allows_warnings_and_build_status(self):
        result = self.run_check(
            "info: GRH: downloading build outputs\n"
            "warning: src/New/Example.lean:3:0: unused variable `h`\n"
            "info: .lake/packages/mathlib/Mathlib/Example.lean:3:0: Nat : Type\n"
            "ℹ [51/52] Replayed New.Example\n"
        )
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_rejects_source_info_with_either_path_spelling(self):
        for prefix in ("", "./"):
            with self.subTest(prefix=prefix):
                diagnostic = f"info: {prefix}src/New/Example.lean:5:0: Nat : Type"
                result = self.run_check(diagnostic)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(diagnostic, result.stderr)

    def test_rejects_a_replayed_tactic_suggestion(self):
        diagnostic = "info: src/New/Spanning/MainTerm/GlobalSieve.lean:296:25: Try this:"
        result = self.run_check(
            "ℹ [51/52] Replayed New.Spanning.MainTerm.GlobalSieve\n"
            + diagnostic + "\n  [apply] ring_nf\n"
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(diagnostic, result.stderr)


if __name__ == "__main__":
    unittest.main()
