# External contribution log

- Record only verified submissions to Open Math Agents, Google DeepMind formal-conjectures, and posted Left to Solve notes.
- Verify the host outcome and event time before adding or updating an `index.json` record. Keep closed, superseded, and posted-note records; acceptance by a checker alone is not a merge.
- Preserve exact submitted Lean copies under `proofs/` and authentic posted notes under `notes/`. Do not add a personal research notebook, local proof campaign, or personal-repository milestone.
- Keep the root README to the generated four-column contribution table: Project, Problem/step, Status, PR. Use the short linked labels and status badges.
- Update records with `scripts/add-entry`; run `scripts/add-entry --render`, `scripts/add-entry --check`, and `python3 -m unittest discover -s tests` before contributing. See [the update instructions](scripts/README.md).
