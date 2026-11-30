# Menus for a prescribed representation histogram

Fix a finitely supported rational probability vector \(\mu\) on the nonnegative integers with mean one. In a group \(|G|=ab\), draw a uniform \(b\)-element subset \(B\). A prescribed menu of \(a\)-element sets succeeds if at least one \(A\) realizes the histogram \(\mu\) of the ordered representation counts of \(B+A\). The index of the successful summand may depend on \(B\).

The sharp exponential menu rate is
\[
 D=\sum_{\mu_j>0}\mu_j\log\frac{\mu_j}{e^{-1}/j!}.
\]
For every \(\varepsilon>0\), any menu of size at most \(\exp(b(D-2\varepsilon))\) has success probability at most \(\exp(-\varepsilon b)\), uniformly in the group for all sufficiently large \(a,b\). For every fixed profile there is a family of coordinate subgroups with log menu budget divided by \(b\) tending to \(D\) and success probability tending to one. [Joint theorem](typed-coordinate-menus/Green51TypedCoordinateMenus.lean) · [Fixed-summand entropy bound](OCCUPANCY-TYPES.md)

For the construction choose nonnegative integers \(w_j\) with \(W=\sum_j w_j=\sum_j j w_j>0\), let \(b=nW\) and put \(m_j=n w_j\). In \(G=(\mathbb Z/b\mathbb Z)^L\), summand \(i\) is the subgroup with coordinate \(i\) equal to zero. With \(b\) independent labels sampled with replacement, the probability of the required profile in one coordinate is exactly
\[
 p_n=\frac{(b!)^2}{b^b\prod_j m_j!\prod_j(j!)^{m_j}} .
\]
The coordinates are independent for these draws. Conditioning the complete array on having distinct rows gives the uniform \(b\)-subset experiment. Thus the actual success probability differs from \(1-(1-p_n)^L\) by at most the probability of a repeated row. This tends to zero already for \(L\ge3\). In particular \(Lp_n\to c\ge0\) gives the limit \(1-e^{-c}\), and \(Lp_n\to\infty\) gives one. The theorem supplies explicit integral budgets for both regimes. [Single-coordinate count](typed-coordinate-menus/Green51MultiplicityWordCounts.lean) · [Transfer to actual group representations](typed-coordinate-menus/Green51CoordinateTypeHistograms.lean) · [Finite error](typed-coordinate-menus/Green51ConditionalTypeTrials.lean) · [Window](typed-coordinate-menus/Green51CoordinateTypeWindow.lean)

There is also an explicit prefactor. With \(s=\#\{j:w_j>0\}\),
\[
 p_n e^{bD}n^{s/2-1}\longrightarrow
 \frac{2\pi W}{\prod_{w_j>0}\sqrt{2\pi w_j}}.
\]
For example, when the requested multiplicities are zero or two in equal proportions, \(D=1-(\log 2)/2\) and \(p_n\sim 2e^{-bD}\). For the profile concentrated at one this yields the permutation probability \(b!/b^b\). [Stirling limit](typed-coordinate-menus/Green51ColumnStirlingLimits.lean) · [Entropy of the budget](typed-coordinate-menus/Green51ProfileMenuBudgets.lean) · [Exact tiling special case](EXACT-TILING-MENUS.md)

The independent-ball occupancy distribution and its large deviations are classical. Here the uniform upper bound uses every prescribed summand in every finite group, and the attaining menus consist of coordinate subgroups. Green 51's extremal affine-dimension question remains open. [Dupuis, Nuzman and Whiting](https://arxiv.org/abs/math/0410174) · [Csiszár on empirical types](https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf)

Independent enumeration checked 86,571 ordered arrays and 4,986 fixed-size subsets. It compared 13,162 physical coordinate-subgroup histograms, 27 fixed-size probability bounds and 44 one-coordinate factorial counts.

Independent qualification checked 59 notebook source hashes and 62 kernel objects. There were 33 prior dependency-closed receipts and 29 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 63 new declarations and 239 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TypedCoordinateMenus
~~~
