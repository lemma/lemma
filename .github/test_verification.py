import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from verification import main, previous_run


class VerificationTest(unittest.TestCase):
    repository = "lemma/lemma"
    key = "a" * 64

    def setUp(self):
        self.origin = {"id": 42, "head_sha": "b" * 40, "head_branch": "main"}
        self.artifact = {
            "name": f"verified-core-{self.key}",
            "expired": False,
            "workflow_run": self.origin,
        }
        self.run_metadata = {
            **self.origin,
            "path": ".github/workflows/quality.yml",
            "repository": {"full_name": self.repository},
            "head_repository": {"full_name": self.repository},
            "event": "push",
            "conclusion": "success",
        }

    def lookup(self):
        get = Mock(side_effect=[{"artifacts": [self.artifact]}, self.run_metadata])
        return previous_run(get, self.repository, self.key)

    def test_exact_main_push(self):
        self.assertEqual(self.lookup(), 42)

    def test_missing_result(self):
        get = Mock(return_value={"artifacts": []})
        self.assertIsNone(previous_run(get, self.repository, self.key))

    def test_api_unavailable_requires_full_verification(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            output.touch()
            env = {
                "GITHUB_API_URL": "https://api.github.com",
                "GITHUB_REPOSITORY": self.repository,
                "GITHUB_OUTPUT": str(output),
                "GH_TOKEN": "",
            }
            with (
                patch.dict(os.environ, env),
                patch("sys.argv", ["verification.py", self.key]),
                patch("urllib.request.urlopen", side_effect=TimeoutError("timeout")),
                patch("builtins.print") as log,
            ):
                main()
            log.assert_called_once_with(
                "::warning::Cannot confirm Core verification (timeout). Verifying in full."
            )
            self.assertEqual(output.read_text(), "")

    def test_only_exact_live_artifacts(self):
        for field, value in [
            ("name", "verified-core-" + "c" * 64),
            ("expired", True),
            ("workflow_run", None),
            ("workflow_run", {**self.origin, "head_branch": "topic"}),
        ]:
            with self.subTest(field=field):
                original = self.artifact[field]
                self.artifact[field] = value
                self.assertIsNone(self.lookup())
                self.artifact[field] = original

    def test_only_successful_main_quality_pushes_in_this_repository(self):
        for field, value in [
            ("id", 43),
            ("path", ".github/workflows/release.yml"),
            ("repository", {"full_name": "fork/lemma"}),
            ("head_repository", {"full_name": "fork/lemma"}),
            ("event", "pull_request"),
            ("event", "pull_request_target"),
            ("head_branch", "topic"),
            ("head_sha", "c" * 40),
            ("conclusion", "failure"),
            ("conclusion", "cancelled"),
            ("conclusion", None),
        ]:
            with self.subTest(field=field, value=value):
                original = self.run_metadata[field]
                self.run_metadata[field] = value
                self.assertIsNone(self.lookup())
                self.run_metadata[field] = original


if __name__ == "__main__":
    unittest.main()
