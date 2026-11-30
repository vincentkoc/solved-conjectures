# How many summands suffice to leave a prescribed fraction uncovered?

Let \(G\) be a finite group of order \(ab\), written additively. Prescribe a family of \(a\)-element sets \(A\), and then sample a uniform \(b\)-element set \(B\). The family succeeds if some \(B+A\) misses at most a fraction \(\delta\) of \(G\). Only the uncovered fraction is prescribed. The successful summand can depend on \(B\).

For \(0<\delta<e^{-1}\), there is a unique \(0<t<1\) with
\[
\delta=\frac{t-1+e^{-t}}{t}.
\]
The sharp exponential rate for the family size is
\[
I(\delta)=1-t+\delta\log\bigl(1+(t-1)e^t\bigr).
\]

* For every \(\varepsilon>0\), take any sequence with \(a,b\to\infty\). If \(\log(1+|\mathcal A|)\le b(I(\delta)-2\varepsilon)\), the fraction of successful samples is eventually at most \(e^{-\varepsilon b}\). This holds in every finite group, including noncommutative groups.
* For every \(\varepsilon>0\), products of cyclic groups admit coordinate-subgroup families with \(\log(1+|\mathcal A|)\le b(I(\delta)+\varepsilon)\) eventually and success probability tending to one. The construction takes \(b=nW\) for a fixed positive integer \(W\) depending on the accuracy and the target. Both \(a\) and \(b\) grow.
* At every \(\delta\ge e^{-1}\), the same construction achieves success tending to one within every positive exponential budget. Below \(e^{-1}\), the rate lies strictly between zero and one and decreases strictly with \(\delta\). Exact coverage at \(\delta=0\) has rate one. [Sharp frontier](empty-bin-frontier/Green51EmptyBinFrontier.lean) · [Rate monotonicity](empty-bin-frontier/Green51EmptyBinRateSlope.lean) · [Exact coverage](EXACT-TILING-MENUS.md)

The classical empty-bin large-deviation rate comes from uniform independent allocation. In the group problem a regular-read inequality bounds the weighted generating function of the actual representation counts. Tilting the empty bin by \(1+(t-1)e^t\) gives the upper bound uniformly over all prescribed summands. For attainment, truncate the tilted profile at a finite multiplicity and round its high-multiplicity probabilities down. The empty and singleton counts absorb the two integer constraints. This preserves mean one, leaves at most the prescribed fraction empty, and approaches the rate from above. The fixed-size coordinate-histogram theorem then supplies the family. [Dupuis, Nuzman and Whiting on occupancy large deviations](https://arxiv.org/abs/math/0410174) · [Group upper bound](empty-bin-frontier/Green51EmptyBinMenuUpper.lean) · [Rational approximations](empty-bin-frontier/Green51EmptyBinRationalTypes.lean) · [Coordinate histograms](TYPED-COORDINATE-MENUS.md)

An independent calculation checked 564 compatible profile costs, 144 balanced approximations, and 536 exact weighted inequalities over 116,512 cyclic subset pairs. Green 51's extremal affine-dimension question remains open.

Independent qualification checked 80 notebook source hashes and 83 kernel objects. There were 59 prior dependency-closed receipts and 24 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 68 new declarations and 335 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51EmptyBinFrontier
~~~
