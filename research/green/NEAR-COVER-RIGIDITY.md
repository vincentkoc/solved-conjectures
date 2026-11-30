# Representation counts of near-cover witnesses

Let \(|G|=ab\), let \(\mathcal A\) be a prescribed family of \(a\)-element subsets, and sample a uniform \(b\)-element subset \(B\). For \(A\in\mathcal A\), write \(r_{B,A}(x)=|\{(u,v)\in B\times A:u+v=x\}|\). Its empirical law gives each \(x\in G\) the same weight. The group may be noncommutative.

Fix \(0<t\le1\). Put
\[
\delta=\frac{t-1+e^{-t}}t,\quad y=1+(t-1)e^t,\quad I=1-t+\delta\log y .
\]
Among the witnesses \(A\) that leave at most \(\delta|G|\) sites uncovered, consider the empirical law of \(r_{B,A}\). Compare it with the probability law
\[
\nu_0=\delta,\qquad \nu_j=e^{-t}\frac{t^{j-1}}{j!}\quad(j\ge1).
\]
Suppose \(a,b\to\infty\) and the upper limit of \(b^{-1}\log(1+|\mathcal A|)\) is at most \(I+\gamma\). For every \(\eta>0\) and \(0<\rho<2\eta^2-\gamma\), the probability that **any** witness has a discrepancy of at least \(\eta\) on **any** finite set of multiplicities is eventually at most \(e^{-\rho b}\). Finite sets determine total variation on the nonnegative integers. Both the witness and the test set may be chosen after observing \(B\). [All-group theorem](near-cover-rigidity/Green51NearCoverRigidity.lean) · [Near-cover threshold](EMPTY-BIN-FRONTIER.md)

One sequence of products of cyclic groups attains the rate \(I\), with near-cover success tending to one. Its coordinate subgroups are distinct, and the normalized logarithm of their actual number tends to \(I\). On this same sequence, every \(\eta>0\) admits every suppression exponent \(\rho<2\eta^2\) with \(\rho>0\). At \(t=1\) the reference law is \(\mathrm{Pois}(1)\) and the menu rate is zero. [Attaining sequence](near-cover-rigidity/Green51OptimalCoordinateEntropy.lean) · [Converse](near-cover-rigidity/Green51CoverRateConverse.lean)

The finite proof tilts the uncovered sites and the sites in one test set simultaneously. A regular-read bound controls the group partition function, and the centered Bernoulli case of Hoeffding's lemma gives the quadratic penalty. For a finite prefix \(R\) with \(\nu(R)\ge1-\eta+\sigma\), its \(2^{|R|}\) subsets detect every discrepancy of at least \(\eta\) by a deficit of at least \(\sigma\). This gives a fixed-size estimate before taking either group parameter to infinity. The tilted profile also appears in the classical theory of occupancy large deviations. [Double tilt](near-cover-rigidity/Green51DeficientMassPartition.lean) · [Finite histogram bound](near-cover-rigidity/Green51AtypicalCoverSamples.lean) · [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) · [Dupuis, Nuzman and Whiting](https://arxiv.org/abs/math/0410174)

Independent finite checks covered 4,736 weighted inequalities over 72,672 sample pairs, including noncommutative examples in \(S_3\). They also checked 3,000 two-point bounds and 98,000 finite witnesses for total variation. Green 51’s general extremal question remains open.

Independent qualification checked 96 notebook source hashes and 99 kernel objects. There were 80 prior dependency-closed receipts and 19 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 55 new declarations and 395 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51NearCoverRigidity
~~~
