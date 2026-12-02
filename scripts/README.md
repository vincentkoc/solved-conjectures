# Updating the contribution log

This repository records verified work on [Open Math Agents](https://github.com/lefttosolve2/open-math-agents), [Google DeepMind formal-conjectures](https://github.com/google-deepmind/formal-conjectures), and [Left to Solve](https://lefttosolve.com). The source of truth is [index.json](../index.json).

Verify a PR's status and event time on its host. For a posted note, verify its note ID, problem and public activity. Keep closed and superseded submissions; a checker acceptance is not a host merge. Personal research and this repository's own PRs are not contribution records.

Run `scripts/add-entry --help` for the fields. Use a stable `--id`, such as `oma-5203`, `formal-conjectures-8861`, or `lts-note-59706`. An existing ID permits partial updates; supply the verified status-event timestamp when the event changes. The selected project supplies its canonical URL.

Use `--date-utc` at the host's precision, to the minute or second, and supply its UTC calendar date with `--date` for a new entry. Existing date fields are preserved, including historical conventions. Sorting uses the UTC timestamp and ID.

Archive the exact submission with `--lean`, or a posted note with `--notes-file`. Default destinations are `proofs/<project>/<filename>` and `notes/<problem>.md`. An explicit `--dest` must stay within the matching archive directory. All record and destination checks run before copying. Specify `--ai-assistance` or `--no-ai-assistance` only when known; unspecified disclosure is not inferred.

After an update, run:

```sh
python3 scripts/add-entry --render
python3 scripts/add-entry --check
python3 -m unittest discover -s tests
```

Rendering updates the root contribution table and [submitted-proof index](../proofs/README.md), without rewriting the ledger. Checking verifies host links, archive coverage and both generated tables. The archived Lean files are built in their original host project at the submission revision; this repository is not a Lean package.
