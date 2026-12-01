# The degree patterns in minimum cubic graph covers

Let $K$ have $2^m$ elements with $m\ge3$ odd. Take $m+1$ univariate polynomials of degree at most three whose graph sumsets cover every point $(h,v)$ with $h\ne0$. Exactly two degree patterns can occur.

* Every polynomial has degree three and they all have the same leading coefficient.
* Exactly one polynomial has degree at most two. The other $m$ leading coefficients $u_i$ give a bijection $t\mapsto(\operatorname{Tr}(t/u_i))_i$ from $K$ to the binary $m$-cube.

Both patterns occur. Independent quadratic shears of $x^3$ realize the first. For the second, choose the reciprocals of the $u_i$ to represent the coordinate functionals of a binary basis under the trace pairing. Take the graphs of $u_i x^3$ and the zero polynomial. [Polynomial alternatives and construction](extremal-cubic-graph-covers/Green51ExtremalSheetTypes.lean) · [Minimum number of graphs](ODD-CUBIC-OMISSION-SPECTRUM.md)

Write $s=1/h$ and $t=v/h^3$. The genuine cubics give a binary linear map $L$ on $K^2$ whose zeroes with $s\ne0$ are precisely their common omissions. With no lower-degree sheet, coverage holds exactly when $\operatorname{rank}L=m+\operatorname{rank}V$, where $V(t)=L(0,t)$. At the minimum family size the vertical rank can then be at most one. All its nonzero trace coordinates coincide, forcing equality of the leading coefficients by the nondegeneracy of the trace pairing. [Exact rank criterion](extremal-cubic-graph-covers/Green51CubicRankIdentity.lean) · [Leading coefficients](extremal-cubic-graph-covers/Green51CubicVerticalRank.lean)

Every nonempty vertical fibre of the common kernel is a translate of $\ker V$. If $\ell$ lower-degree polynomials occur, each supplies one value of $t$ at a given $s$. Covering a nonempty fibre forces $2^{m-\operatorname{rank}V}\le\ell$. Since there are at most $m+1-\ell$ genuine cubics, this leaves only $\ell=1$ and $\ell=2$. In the two-companion case $V$ is onto with one-dimensional kernel. Write its nonzero element as $c$. Every $s\ne0$ then needs two values differing by $c$. The two companion values have the form $b_j s+a_j s^2$. Their difference is additive in $s$, so it cannot equal the same nonzero $c$ everywhere off the origin when $|K|>2$. [Fibre counts](extremal-cubic-graph-covers/Green51CubicActiveFibres.lean) · [Rank budgets](extremal-cubic-graph-covers/Green51CubicCoverRanks.lean) · [Two-companion obstruction](extremal-cubic-graph-covers/Green51MixedCubicDichotomy.lean)

For a single companion, the bijection $V$ gives exactly one missing $t$ on each genuine-cubic fibre. A proposed lower-degree polynomial $d x^2+e x+z$ completes coverage precisely when $L(s,d s+e s^2)=0$ for every $s$. The all-genuine case has its own exact joint rank test above. [Single-companion criterion](extremal-cubic-graph-covers/Green51CubicSingleCompanion.lean)

The derivative computation and trace pairing use classical properties of the binary Gold cubic. Alon studied the punctured-subspace complement as an example in the one-sumset problem. The classification here applies to ordinary polynomial degree at most three. [Bending and Fon-Der-Flaass](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r34) · [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Canonical Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Over the field of order eight, the 120 distinct graph-sumset masks yield 8,214,570 four-mask families. Exactly 392 covering families use four genuine cubics, all with a shared leading coefficient. Another 1,792 use one lower-degree graph. Every remaining family leaves a nonvertical point uncovered.

Independent qualification checked 77 notebook source hashes and 80 kernel objects. There were 70 prior dependency-closed receipts and 10 fresh checks, including both pinned host modules and the literal comparison. The 7 new modules matched independently compiled objects byte for byte. All 16 new declarations and 353 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ExtremalSheetTypes
~~~
