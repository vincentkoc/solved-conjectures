# Affine flats at square-root cardinality

Write \(d(n,\alpha)\) for the largest affine dimension guaranteed in \(A+A\) whenever \(A\subseteq\mathbb F_2^n\) has density at least \(\alpha\). For every \(n\ge1\), with \(L=\lfloor\log_2 n\rfloor\),
\[
 d(n,2^{-n/2})\le 4L+4\lfloor\log_2(L+1)\rfloor+36.
\]
In particular, for each fixed \(\varepsilon>0\) and every sufficiently large \(n\), there is a set of exactly \(2^{\lceil n/2\rceil}\) points whose two-fold sumset contains no affine subspace of dimension greater than \((4+\varepsilon)\log_2 n\). This quantifies the square-root boundary for the preceding normalized-dimension limit. The correct order of the largest guaranteed dimension at this boundary remains undetermined here. [Exponential density rates](EXPONENTIAL-DENSITY-RATE.md) · [Green's problem 51](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51)

More generally, for every integer \(1\le m\le 2^n\) there is a set of exactly \(m\) points with maximum affine dimension in its sumset at most
\[
 \max(2\lceil\log_2 m\rceil-n,0)+4L+4\lfloor\log_2(L+1)\rfloor+35.
\]
For example, the upper bound stays logarithmic when \(m\) exceeds the square root of the cube size by any fixed polynomial factor in \(n\).

The earlier finite random-image criterion supplies a seed of size \(2^a\) in \(N\) dimensions. With \(t=QN\), its counting inequalities hold if \(2a+k+8+\lfloor(k+1)/Q\rfloor\le N\) and \((2t+1)^2<2^k\). Taking the product with a full cube increases the size by a power of two and the maximum affine dimension by at most the number of added coordinates. Taking \(Q=L+1\) bounds the two logarithmic costs explicitly. In the remaining small dimensions a coordinate subspace suffices. Subsets of the resulting sets give the prescribed integer cardinalities. [Finite random-image criterion](RANDOM-SUMSET-OBSTRUCTIONS.md)

The primary declarations are `Green51BirthdayFlatBound.original`, `witnesses` and `exact_size`. The host comparison instantiates the pinned Green 51 density function and the actual finite sumset without changing the ambient group. A separate finite calculation enumerated all 65,812 input sets in dimensions one through four. The minimum at cardinality \(2^{\lceil n/2\rceil}\) was respectively 1, 1, 2 and 2. Parameter arithmetic was also checked at 132,491 cardinality budgets across dimensions up to \(2^{40}+1\).

Independent qualification checked 241 notebook source hashes and 244 kernel objects. There were 232 prior dependency-closed receipts and 12 fresh checks, including both pinned host modules and the literal comparison. The 9 new modules matched independently compiled objects byte for byte. All 24 new declarations and 837 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51BirthdaySumsetDimension
~~~
