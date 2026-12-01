"""Complete a specified pure quintet packing by the two-pole component test.

Input JSON has regular_points n and pure_quintets (lists with five distinct
labels in range(n)). The new poles have labels n and n+1. Return one complete
block list, or null when this particular packing has no completion.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import comb
from pathlib import Path


def complete(regular_points, pure_quintets):
    """Search all eligible component selections until the first completion."""
    if type(regular_points) is not int or regular_points < 0:
        raise ValueError("regular_points must be a nonnegative integer")
    points = range(regular_points)
    pure = set()
    leave = set(combinations(points, 3))
    for row in pure_quintets:
        if len(row) != 5 or any(type(x) is not int or x not in points for x in row):
            raise ValueError("each pure block must have five labels in range")
        block = tuple(sorted(row))
        if len(set(block)) != 5 or block in pure:
            raise ValueError("repeated label or repeated pure block")
        faces = set(combinations(block, 3))
        if not faces <= leave:
            return None
        leave -= faces
        pure.add(block)

    neighbours = {pair: set() for pair in combinations(points, 2)}
    for x, y, z in leave:
        neighbours[x, y].add(z)
        neighbours[x, z].add(y)
        neighbours[y, z].add(x)
    if any(len(rest) not in (1, 4) for rest in neighbours.values()):
        return None
    groups = {t for t in leave if any(len(neighbours[p]) == 1 for p in combinations(t, 2))}
    if Counter(x for g in groups for x in g) != Counter(points):
        return None
    if any(len(neighbours[p]) != 1 for g in groups for p in combinations(g, 2)):
        return None
    leave -= groups

    candidates = {q for q in combinations(points, 4) if all(t in leave for t in combinations(q, 3))}
    adjacency = {q: set() for q in candidates}
    invalid = set()
    for q in candidates:
        for pair in combinations(q, 2):
            mate = tuple(sorted(set(pair) | (neighbours[pair] - set(q))))
            if mate in candidates:
                adjacency[q].add(mate)
            else:
                invalid.add(q)

    components = []
    through = defaultdict(list)
    visited = set()
    for seed in sorted(candidates):
        if seed in visited:
            continue
        colours = {seed: 0}
        pending = [seed]
        usable = True
        while pending:
            q = pending.pop()
            if q in invalid:
                usable = False
            for mate in adjacency[q]:
                if mate not in colours:
                    colours[mate] = 1 - colours[q]
                    pending.append(mate)
                elif colours[mate] == colours[q]:
                    usable = False
        visited.update(colours)
        if not usable:
            continue
        hits = Counter(t for q in colours for t in combinations(q, 3))
        if any(count != 1 for count in hits.values()):
            continue
        index = len(components)
        for t in hits:
            through[t].append(index)
        components.append((set(hits), colours))

    def choose(uncovered):
        if not uncovered:
            return []
        face = min(sorted(uncovered), key=lambda t: sum(
            components[i][0] <= uncovered for i in through[t]
        ))
        for i in through[face]:
            faces, _ = components[i]
            if faces <= uncovered:
                rest = choose(uncovered - faces)
                if rest is not None:
                    return [i, *rest]
        return None

    selection = choose(leave)
    if selection is None:
        return None
    first = regular_points
    blocks = pure | {(*g, first, first + 1) for g in groups}
    for i in selection:
        blocks.update((*q, first + colour) for q, colour in components[i][1].items())
    triples = Counter(t for b in blocks for t in combinations(b, 3))
    if len(triples) != comb(first + 2, 3) or any(count != 1 for count in triples.values()):
        raise RuntimeError("reconstruction failed direct triple-incidence verification")
    return sorted(blocks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packing", type=Path)
    args = parser.parse_args()
    data = json.loads(args.packing.read_text())
    print(json.dumps(complete(data["regular_points"], data["pure_quintets"])))
