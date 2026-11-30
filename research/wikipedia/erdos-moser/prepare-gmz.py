#!/usr/bin/env python3
"""Prepare two Lean sources from the immutable OMA Erdos-Moser proof."""
import argparse
import hashlib
import re
from pathlib import Path

SOURCE_DIGEST = "25a230908452e081cb24885e73a2933af4f05e5bad61c6d02563290c2a16dca8"
SUPPORT_DIGEST = "ca079bb2dc53b8e6a26cc29c416fcb173c8eff0a6b43df2f5750885a97f7fad5"
FRAGMENTS = {
    "upper": ("gmz_eval_hi", "  have hmain_eq", "  linarith only [hsum_lt"),
    "lower": ("gmz_eval_lo", "  have hα_eq", "  linarith only [hsum_gt"),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i + len(start))]


def prepare(proof, template):
    if sha(proof) != SOURCE_DIGEST:
        raise ValueError("the OMA proof differs from the pinned source")
    source = proof.decode("utf-8")
    namespace = "namespace OMA.ErdosMoserGMZ\n"
    ending = "end OMA.ErdosMoserGMZ\n"
    support = ("import FormalConjectures.Wikipedia.ErdosMoser\nimport Mathlib\n\n"
               + between(source, namespace, ending) + ending)
    if sha(support.encode()) != SUPPORT_DIGEST:
        raise ValueError("unexpected GMZ support bytes")
    names = re.findall(r"^lemma (\w+)", support, re.MULTILINE)
    if len(names) != 16 or len(set(names)) != len(names):
        raise ValueError("unexpected GMZ helper declarations")
    support += "\n" + "".join(f"#print axioms OMA.ErdosMoserGMZ.{n}\n" for n in names)
    result = template
    for side, (name, main_term, final_line) in FRAGMENTS.items():
        body = source.split("lemma " + name + " ", 1)[1]
        spans = [("  set w : ℝ", main_term), ("  have hα2_lt", "  have ha4"),
                 ("  have hexp_dist", final_line)]
        for i, (start, end) in enumerate(spans, 1):
            tag = f"  -- OMA {side} estimate {i}\n"
            if result.count(tag) != 1:
                raise ValueError(f"missing or repeated template marker {tag.strip()}")
            result = result.replace(tag, between(body, start, end))
    return support, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, help="source from the pinned OMA commit")
    parser.add_argument("output", type=Path, help="directory for the two generated modules")
    parser.add_argument("--template", type=Path, default=Path(__file__).with_name(
        "ErdosMoserUniformGeometric.lean.in"))
    args = parser.parse_args()
    support, result = prepare(args.proof.read_bytes(), args.template.read_text())
    args.output.mkdir(parents=True, exist_ok=True)
    for name, text in [("ErdosMoserGMZSupport", support), ("ErdosMoserUniformGeometric", result)]:
        (args.output / f"{name}.lean").write_bytes(text.encode())


if __name__ == "__main__":
    main()
