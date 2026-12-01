import json
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
catalogue = runpy.run_path(str(ROOT / "scripts/add-entry"))
load_notebook = catalogue["load_notebook"]
table_errors = catalogue["table_errors"]


class ResearchIndexTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.note = self.root / "sample.md"
        self.note.write_text("# A bound on |A|\n", encoding="utf-8")
        self.topic = {"id": "test", "title": "Published question", "source": "https://example.org/question",
                      "works": {"sample.md": [42]}}
        self.manifest = self.root / "catalogue.json"
        self.manifest.write_text(json.dumps([self.topic]), encoding="utf-8")
        env = patch.dict(load_notebook.__globals__, {"NOTEBOOK_PATH": self.root / "README.md"})
        env.start()
        self.addCleanup(env.stop)

    def test_each_public_note_has_a_topic_and_evidence(self):
        topics = load_notebook()
        archive = catalogue["notebook_readme"](topics)
        front = catalogue["render_readme"]({"entries": []}, topics)
        self.assertIn(r"[A bound on \|A\|](sample.md)", archive)
        self.assertIn("/pull/42)", archive)
        self.assertIn('<a name="replay"></a>', archive)
        self.assertIn('(research/README.md#test)', front)
        self.assertIn('0 submissions and posted notes', front)
        self.assertEqual([], table_errors(archive, "notebook"))
        self.assertEqual([], table_errors(front, "front"))

    def test_note_cannot_be_lost_or_double_counted(self):
        (self.root / "omitted.md").touch()
        with self.assertRaisesRegex(ValueError, "missing from catalogue.json: omitted.md"):
            load_notebook()
        (self.root / "omitted.md").unlink()
        self.manifest.write_text(json.dumps([self.topic, dict(self.topic, id="other")]), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate research note: sample.md"):
            load_notebook()

    def test_host_note_keeps_minute_precision(self):
        entry = {"id": "lts-note-1", "project": "left-to-solve", "problem": "Published question",
                 "kind": "note", "status": "posted-note", "note_id": 1,
                 "date": "2026-11-27", "date_utc": "2026-11-27T11:04Z"}
        self.assertEqual([], catalogue["validate_entry"](entry))

    def test_source_must_identify_an_external_question(self):
        self.topic["source"] = catalogue["REPOSITORY"] + "/research/sample.md"
        self.manifest.write_text(json.dumps([self.topic]), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "external source"):
            load_notebook()

    def test_duplicate_keys_are_visible(self):
        self.manifest.write_text('[{"works": {}, "works": {}}]', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate catalogue key: works"):
            load_notebook()

    def test_tables_reject_prose_and_unescaped_cell_separators(self):
        text = "| A | B |\n| --- | --- |\n| a | b | c |\n\nold milestone\n"
        self.assertEqual(table_errors(text, "README.md"), [
            "README.md:3: 3 cells in a 2-column table",
            "README.md:5: expected a table row",
        ])
