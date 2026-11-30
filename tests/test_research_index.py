import runpy
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
add_entry = runpy.run_path(str(ROOT / "scripts/add-entry"))
research_table_errors = add_entry["research_table_errors"]


class ResearchIndexTests(unittest.TestCase):
    def test_only_the_milestone_section_is_shared(self):
        section = "## Notebook milestones\n\n- A checked local theorem. [Proof](https://example.org/proof)"
        notebook = "# Notebook\n\n" + section + "\n\n## Results\n\n| Full index |\n"
        self.assertEqual(add_entry["notebook_milestones"](notebook), section)

    def test_milestones_do_not_create_external_entries(self):
        readme = add_entry["render_readme"]({"entries": []})
        milestones, external = readme.split("## External contributions\n\n", 1)
        self.assertIn("## Notebook milestones", milestones)
        self.assertEqual(
            [line for line in external.splitlines() if line.startswith("|")],
            ["| Project | Problem/step | Status | PR |", "| --- | --- | --- | --- |"],
        )

    def test_only_overflowing_rows_are_reported(self):
        table = r"""# Notebook

| Problem | Result | What remains |
| --- | --- | --- |
| A | Short row |
| B | `\|A\|` | Open |
C | Full row | Open
| D | `|A|` | Open |
| E | Result | Open | Stray cell |

Unrelated | prose | outside | the table.
"""
        self.assertEqual(research_table_errors(table), [
            "research/README.md:8: 5 cells in a 3-column table",
            "research/README.md:9: 4 cells in a 3-column table",
        ])
