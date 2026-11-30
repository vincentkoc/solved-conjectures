# Exact dimension at small omission budgets

Fix \(1/\sqrt{2\pi}<c<1/\sqrt{\pi}\). There is a positive integer \(K\) such that the following holds for every sufficiently large \(n\) and every integer \(M\ge0\) with \(KM<n^2\). Among all \(A\subseteq\mathbb F_2^n\) of density at least \(1/2-c/\sqrt n\) for which \(A+A\) omits at most \(M\) vectors, the least possible value of the original Green 51 quantity \(\operatorname{maxCosetDim}(A+A)\) is

| Maximum permitted omissions | Minimum affine dimension |
| --- | --- |
| \(M=0\) | \(n\) |
| \(1\le M\le n\) | \(n-1\) |
| \(n+1\le M<n^2/K\) | \(n-2\) |

Every set of at most \(n\) omitted points lies in some affine hyperplane. Its parallel complement is contained in the double. A half-density root missing exactly one vector attains the middle value. The third lower bound uses the degree-two rank obstruction for missing directions. The upper bound comes from a root whose double is the Hamming ball of radius \(n-2\). The omitted top two layers form an affine basis, so they meet every affine hyperplane. [Exact minimum](affine-basis-omissions/Green51ExactOmissionBudgets.lean) · [Quadratic omission bound](affine-basis-omissions/Green51SparseObstructionFrontier.lean)

The odd-dimensional construction takes the ball of radius \(k-1\) in dimension \(2k+1\) and adds a family of \(k\)-subsets. Its double is exactly the radius-\((2k-1)\) ball if and only if this family is intersecting and every pair of coordinates is disjoint from some member. Frankl's classical three-block family satisfies these two conditions. For \(k\ge4\) it gives a root with at least \(2^{2k}-\binom{2k}{k}-3k\) points. Together with the even-dimensional construction, this gives the required root in every dimension \(n\ge9\), within \(3n/2^n\) of the hyperplane density threshold from below. [Layer criterion](affine-basis-omissions/Green51IntersectingLayerDoubles.lean) · [Odd-dimensional bound](affine-basis-omissions/Green51OddShellRealizations.lean) · [All dimensions](affine-basis-omissions/Green51AllRankShellBudgets.lean) · [Frankl's family in Kupavskii, Eq. (1.2)](https://arxiv.org/html/2405.02621v2)

Independent finite enumeration compared the layer criterion against 260,352 individual vector memberships across 1,443 families, including all 30 labelled Fano planes. A separate exhaustive check found an affine hyperplane in each of the 57,701 doubles with at most \(n\) missing vectors arising from roots in dimensions two through four.

Independent qualification checked 147 notebook source hashes and 150 kernel objects. There were 65 prior dependency-closed receipts and 85 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 26 new declarations and 622 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ExactOmissionBudgets
~~~
