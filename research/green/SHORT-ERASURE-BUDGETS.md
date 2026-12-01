# Shortest cubic shear lists under up to three erasures

Let \(K=\mathbb F_{2^m}\) with \(m\ge2\). Fix the initial cubic graphs and let \(S\) be the labels of the nonvertical displacements their sumsets miss. A list of \(n\) normalized shears has to work after an observer erases any \(d\) positions. For every nonzero leading coefficient \(a\) and every subset of \(S\), the span of the surviving shears must supply a final graph that leaves exactly that subset uncovered, for every constant term.

Write \(s=|S|\). For \(s>0\), a list exists exactly when the horizontal coordinates of \(S\) are linearly independent over \(\mathbb F_2\) and the indicated inequality holds.

| erasures allowed | condition on the original list length |
| --- | --- |
| 0 | \(s\le n\) |
| 1 | \(s<n\) |
| 2 | \(s\le n\) and \(n+1\le 2^{n-s}\) |
| 3 | \(s\le n\) and \(2n\le 2^{n-s}\) |

When \(S\) is empty every budget works. For every initial sample, three erasures at length \(n+1\) are feasible exactly when two are feasible at length \(n\). The list may be chosen for the given initial sample, before the erased positions and desired pattern are revealed. [Physical budgets](short-erasure-budgets/Green51ShortShearBudgets.lean) · [Trace evaluation and lifts](short-erasure-budgets/Green51ExactErasedShearImages.lean)

The image of the trace evaluations is a binary code of length \(n\), dimension \(s\), and minimum distance greater than \(d\). Its parity-check columns in \(n-s\) bits have no nonempty zero sum on at most \(d\) positions. Conversely, such columns give a syndrome kernel containing an \(s\)-dimensional code. Every generator matrix for the code lifts to actual field shears when the horizontal coordinates are independent. [Quotient and kernel](short-erasure-budgets/Green51ShearParityChecks.lean) · [Classical construction, Hamming (1950)](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)

Two erasures require distinct nonzero parity-check columns. At equality these exhaust the nonzero vectors. For three erasures, adding any column translates the set of columns disjointly from itself. At equality its complement is a subgroup of index two and the columns fill the other coset. Choosing columns in such a coset gives the full range of shorter lengths. [Sharp finite constructions](short-erasure-budgets/Green51ShortSyndromeConstructions.lean) · [Equality cases](short-erasure-budgets/Green51SaturatedSyndromeColumns.lean)

An independent enumeration of all 32,494 positive-dimensional binary linear codes of lengths one through seven checked 84 length, dimension and erasure combinations. The unrestricted Green 51 problem remains open.

Independent qualification checked 811 notebook source hashes and 814 kernel objects. There were 801 prior dependency-closed receipts and 13 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 38 new declarations and 2852 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ShortShearBudgets
~~~
