import json
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
catalogue = runpy.run_path(str(ROOT / "scripts/add-entry"))


def host_record(**changes):
    return {
        "id": "oma-42",
        "project": "open-math-agents",
        "project_url": "https://github.com/lefttosolve2/open-math-agents",
        "problem": "Example.step",
        "label": "Example",
        "problem_url": "https://lefttosolve.com/p/Example.step",
        "kind": "proof",
        "status": "open",
        "pr": "https://github.com/lefttosolve2/open-math-agents/pull/42",
        "pr_number": 42,
        "date": "2026-11-27",
        "date_utc": "2026-11-27T23:17Z",
        "files": [],
        **changes,
    }


class ContributionTests(unittest.TestCase):
    def test_original_four_columns_badges_labels_and_sorting(self):
        old = host_record(id="oma-1", pr_number=1, pr="https://github.com/lefttosolve2/open-math-agents/pull/1",
                          date_utc="2026-11-27T10:00:00Z", status="superseded")
        current = host_record(files=["proofs/open-math-agents/Example.lean"])
        text = catalogue["render_readme"]({"entries": [old, current]})
        self.assertTrue(text.startswith("| Project | Problem/step | Status | PR |\n"))
        self.assertEqual(4, len(text.splitlines()))
        self.assertEqual([], catalogue["table_errors"](text, "README.md"))
        self.assertLess(text.index("[#42]"), text.index("[#1]"))
        self.assertIn('[OMA](https://github.com/lefttosolve2/open-math-agents)', text)
        self.assertIn('[\x60Example\x60](proofs/open-math-agents/Example.lean)', text)
        self.assertIn('alt="open"', text)
        self.assertIn('alt="superseded"', text)
        self.assertEqual(current["date"], "2026-11-27")
        self.assertNotIn("research", text)
        self.assertNotIn("Date", text)

    def test_all_live_records_and_archive_projection(self):
        data = json.loads((ROOT / "index.json").read_text())
        self.assertEqual([], catalogue["validate_index"](data))
        self.assertEqual((ROOT / "proofs/README.md").read_text(), catalogue["proof_archive"](data))
        self.assertEqual({"open-math-agents", "formal-conjectures", "left-to-solve"},
                         {entry["project"] for entry in data["entries"]})

    def test_only_selected_host_events_are_accepted(self):
        bad = [
            {"project": "solved-conjectures"},
            {"project": ["open-math-agents"]},
            {"project_url": "https://github.com/vincentkoc/solved-conjectures"},
            {"pr": "https://github.com/vincentkoc/solved-conjectures/pull/42"},
            {"pr_number": 43},
            {"pr_number": True},
            {"event_url": "https://lefttosolve.com/a/example"},
            {"superseded_by": "https://github.com/example/other/pull/1"},
            {"problem_url": "https://github.com/vincentkoc/solved-conjectures/pull/1"},
            {"problem_url": "https://lefttosolve.com@evil.example/p/fake"},
            {"problem_url": "https://example.org:invalid/problem"},
            {"problem_url": None},
            {"date_utc": "2026-02-30T10:00Z"},
            {"date": "2026-13-01"},
        ]
        for changes in bad:
            with self.subTest(changes=changes):
                self.assertTrue(catalogue["validate_entry"](host_record(**changes)))
        self.assertEqual([], catalogue["validate_entry"](
            host_record(problem_url="https://oeis.org/A326097")))

    def test_minute_note_preserves_event_and_problem_links(self):
        note = {
            "id": "lts-note-1", "project": "left-to-solve",
            "project_url": "https://lefttosolve.com",
            "problem": "Example.step", "problem_url": "https://lefttosolve.com/p/Example.step",
            "kind": "note", "status": "posted-note", "note_id": 1,
            "event_url": "https://lefttosolve.com/a/example?activity=3#activity",
            "date": "2026-11-27", "date_utc": "2026-11-27T11:04Z", "files": [],
        }
        self.assertEqual([], catalogue["validate_entry"](note))
        text = catalogue["render_readme"]({"entries": [note]})
        self.assertIn(note["problem_url"], text)
        self.assertIn(note["event_url"], text)
        self.assertIn('alt="note"', text)
        self.assertEqual(note["date_utc"], "2026-11-27T11:04Z")
        for changes in ({"note_id": -1}, {"event_url": "https://example.org/note"},
                        {"problem_url": "https://lefttosolve.com.evil.example/p/Example.step"}):
            self.assertTrue(catalogue["validate_entry"]({**note, **changes}))

    def test_rendered_cells_escape_table_delimiters(self):
        text = catalogue["render_readme"]({"entries": [
            host_record(label="A | B\n<C>", status="closed", reason='duplicate "note" | pending')
        ]})
        self.assertEqual([], catalogue["table_errors"](text, "README.md"))
        self.assertIn(r"A \| B &lt;C&gt;", text)
        self.assertIn("&quot;note&quot;", text)


class CommandTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "scripts").mkdir()
        shutil.copy2(ROOT / "scripts/add-entry", self.root / "scripts/add-entry")
        (self.root / "proofs").mkdir()
        (self.root / "notes").mkdir()
        self.index = self.root / "index.json"
        self.index.write_text('{"version": 1, "entries": []}\n')
        self.source = self.root / "submission.lean"
        self.source.write_text("theorem submission : True := True.intro\n")

    def cli(self, *args):
        return subprocess.run([sys.executable, str(self.root / "scripts/add-entry"), *args],
                              capture_output=True, text=True, cwd=self.root)

    def add(self, *extra):
        return self.cli("--id", "oma-42", "--project", "open-math-agents",
                        "--problem", "Example.step", "--kind", "proof", "--status", "open",
                        "--date", "2026-11-27", "--date-utc", "2026-11-27T23:17Z",
                        "--pr", "https://github.com/lefttosolve2/open-math-agents/pull/42",
                        "--pr-number", "42", *extra)

    def test_cli_without_notebook_and_partial_update(self):
        result = self.add("--lean", str(self.source))
        self.assertEqual(0, result.returncode, result.stderr)
        entry = json.loads(self.index.read_text())["entries"][0]
        self.assertEqual("2026-11-27", entry["date"])
        self.assertEqual("2026-11-27T23:17Z", entry["date_utc"])
        self.assertNotIn("ai_assistance", entry)
        self.assertEqual(self.source.read_bytes(), (self.root / entry["files"][0]).read_bytes())
        self.assertFalse((self.root / "research").exists())
        self.assertEqual(0, self.cli("--check").returncode)
        before = self.index.read_bytes()
        self.assertEqual(0, self.cli("--render").returncode)
        self.assertEqual(before, self.index.read_bytes())
        result = self.cli("--id", "oma-42", "--status", "merged")
        self.assertEqual(0, result.returncode, result.stderr)
        updated = json.loads(self.index.read_text())["entries"][0]
        self.assertEqual({**entry, "status": "merged"}, updated)

    def test_invalid_metadata_cannot_copy_or_update(self):
        before = self.index.read_bytes()
        result = self.add("--lean", str(self.source), "--project-url", "https://example.org")
        self.assertNotEqual(0, result.returncode)
        self.assertEqual(before, self.index.read_bytes())
        self.assertEqual([], list((self.root / "proofs").iterdir()))
        self.assertFalse((self.root / "README.md").exists())

    def test_new_record_requires_explicit_calendar_date(self):
        result = self.cli("--id", "oma-42", "--project", "open-math-agents",
                          "--problem", "Example.step", "--kind", "proof", "--status", "open",
                          "--date-utc", "2026-11-27T23:17Z")
        self.assertEqual(2, result.returncode)
        self.assertIn("--date", result.stderr)
        self.assertEqual([], json.loads(self.index.read_text())["entries"])

    def test_archive_paths_cannot_escape_or_cross_symlinks(self):
        for dest in ("../escape.lean", "/tmp/escape.lean", "proofs/../escape.lean",
                     "research/Example.lean", "proofs//Example.lean",
                     "proofs/Example.md", r"proofs\Example.lean"):
            with self.subTest(dest=dest):
                result = self.add("--lean", str(self.source), "--dest", dest)
                self.assertNotEqual(0, result.returncode)
                self.assertEqual([], json.loads(self.index.read_text())["entries"])
        outside = self.root / "outside"
        outside.mkdir()
        (self.root / "proofs" / "linked").symlink_to(outside, target_is_directory=True)
        result = self.add("--lean", str(self.source), "--dest", "proofs/linked/Example.lean")
        self.assertNotEqual(0, result.returncode)
        self.assertEqual([], list(outside.iterdir()))

    def test_existing_invalid_archive_blocks_copy(self):
        stale = host_record(id="oma-old", files=["proofs/missing.lean"])
        self.index.write_text(json.dumps({"version": 1, "entries": [stale]}))
        before = self.index.read_bytes()
        result = self.add("--lean", str(self.source))
        self.assertNotEqual(0, result.returncode)
        self.assertIn("missing file", result.stderr)
        self.assertEqual(before, self.index.read_bytes())
        self.assertEqual([], list((self.root / "proofs").iterdir()))

    def test_check_detects_stale_table_and_unrecorded_archive(self):
        self.assertEqual(0, self.add().returncode)
        readme = self.root / "README.md"
        readme.write_text(readme.read_text() + "\nextra project clutter\n")
        self.assertNotEqual(0, self.cli("--check").returncode)
        self.assertEqual(0, self.cli("--render").returncode)
        (self.root / "notes" / "unrecorded.md").write_text("Posted note\n")
        result = self.cli("--check")
        self.assertNotEqual(0, result.returncode)
        self.assertIn("host archive missing from index.json", result.stderr)


if __name__ == "__main__":
    unittest.main()
