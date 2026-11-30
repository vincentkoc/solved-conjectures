# A positive density of holes below the tiling threshold

Fix \(0<\varepsilon\le1\) and set
\[
 \delta_\varepsilon=\frac{\varepsilon}{8(1+2\log(16/\varepsilon))}.
\]
In a finite group \(G\) of order \(ab\), choose \(B\) uniformly from the \(b\)-element subsets. Prescribe a family \(\mathcal D\) of \(a\)-element subsets before sampling. If \(\log(1+|\mathcal D|)\le(1-\varepsilon)b\), then as \(a,b\to\infty\), the probability that **any** \(A\in\mathcal D\) has \(|B+A|\ge(1-\delta_\varepsilon)|G|\) is eventually at most \(e^{-\varepsilon b/2}\). At exponential rate one, the previously constructed coordinate-subgroup family covers the whole group with probability tending to one. These quantifiers permit the choice of summand to depend on the sample. [Main theorem and explicit constant](near-tiling-menus/Green51NearTilingMenus.lean) · [Exact-tiling construction](EXACT-TILING-MENUS.md)

The finite inequality controls arbitrary weights on the number of representations. For fixed \(A\), let \(r_B(x)\) count the pairs in \(B\times A\) summing to \(x\). For every \(z>0\) and \(f:\mathbb N\to[0,\infty)\),
\[
 \sum_{B\subseteq G}z^{|B|}\prod_{x\in G} f(r_B(x))^{1/a}
 \ \le\ \left(\sum_{j=0}^a\binom aj z^j f(j)\right)^b .
\]
Equality holds for **every** such weight when \(G=H\times K\) and \(A=H\times\{0\}\), with \(|H|=a\), \(|K|=b\). Each \(k\)-column in the product then contributes its own binomial sum. Taking \(f(j)=e^{\phi(j)}\) gives a finite bound on the number of \(b\)-sets exceeding any prescribed threshold for the sum of \(\phi(r_B(x))\). [Partition inequality](near-tiling-menus/Green51TranslatePartitionBound.lean) · [Simultaneous equality](near-tiling-menus/Green51ExtremalTranslatePartitions.lean) · [Fixed-size level counts](near-tiling-menus/Green51HistogramPressure.lean)

For each \(x\in G\), the representation count reads the sample at the \(a\) centers \(x-A\). Every center occurs in exactly \(a\) such sets. Finner’s generalized Hölder inequality for independent coordinates bounds the product by its one-row binomial transform. The proof uses the notebook’s finite regular version, previously used for prescribed translate covers. Rescaling the Bernoulli weights gives the displayed polynomial. Dupuis, Nuzman and Whiting develop classical large deviations for independent occupancy problems. The finite inequality here permits overlapping translate rows in an arbitrary group. [Finner, 1992](https://doi.org/10.1214/aop/1176989534) · [Finite regular read inequality](Green39RegularReadFamilies.lean) · [Dupuis, Nuzman and Whiting](https://arxiv.org/abs/math/0410174)

Give zero representations weight \(y\in(0,1]\) and all positive counts weight one. The resulting weight is \(y^{|G\setminus(B+A)|/a}\). With \(z=t/a\), the one-row estimate \((1+t/a)^a\le e^t\) bounds the extra factor per sample point by \((e^t-1+y)/(t y^\delta)\), relative to the exact-tiling count scale \(a^b\). Taking \(t=\varepsilon/16\), \(y=t^2\), and \(\delta=\delta_\varepsilon\) makes its logarithm at most \(\varepsilon/4\). The exact binomial denominator converts the count to a fixed-size probability. [Finite counting estimate](near-tiling-menus/Green51ScaledHoleCounts.lean) · [Cost of the parameters](near-tiling-menus/Green51NearCoverParameters.lean) · [Fixed-size limit](near-tiling-menus/Green51RobustTilingThreshold.lean)

Independent integer enumeration checked 3,744 weighted partition inequalities, including 1,161 equalities for subgroup cosets, and 3,570 fixed-size hole bounds. The examples included cyclic groups, a binary cube and the noncommutative symmetric group on three letters. The Green 51 affine-dimension question remains open.

Independent qualification checked 31 notebook source hashes and 34 kernel objects. There were 15 prior dependency-closed receipts and 19 fresh checks, including both pinned host modules and the literal comparison. The 13 new modules matched independently compiled objects byte for byte. All 58 new declarations and 128 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51NearTilingMenus
~~~
