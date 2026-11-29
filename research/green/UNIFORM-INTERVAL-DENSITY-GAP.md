# A uniform density gap for interval sum rectangles

Let \(A\subseteq\mathbb Z/N\mathbb Z\) have \(k\) elements. Partition \(A\) into any number of parts. Call two parts \(Y,Z\) eligible if some cyclic interval \(I=a+[0,L)\), with \(2\le L\le N\), satisfies
\[
3000|Y||Z|\le3001L,\qquad 2999L\le3000|(Y+Z)\cap I|.
\]
Each pair may choose its own length and translate. Let \(H\) be the number of residues in the union of the **full** sumsets \(Y+Z\) of eligible pairs, including sums outside their intervals. Then
\[
12514H\le6256k^2.
\]
In particular, for \(k^2\le2N+B\) and \(H\ge N-h\), one has \(k^2\le6257(B+2h)\) and \(2N\le6256B+12514h\). [Finite density and error inequalities](Green33IntervalTuranDensity.lean)

At the size in Green 33, \(k/\sqrt N\to\sqrt2\), the upper limit of \(H/N\) is at most \(6256/6257\), uniformly over the partition at each order. In any such family of full ordinary bases, a fraction at least \(1/6257-o(1)\) of all residues has every representation outside the eligible pairs. This excludes constructions that aim to account for density-one coverage by these almost filled intervals. The unrestricted existence question at \(\sqrt2\) remains open. The theorem **green_iff_interval_gap** adds the uniform partition bound directly to the original frequent-witness statement. [Critical density and equivalence](Green33CriticalIntervalDensity.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Why the number of lengths drops out

Suppose \(X+Y\) nearly fills such an interval. Averaging over \(x\in X\) gives a translate containing at least \(99\%\) of \(Y\). Its length is at most \(3000|X||Y|/2999\). If \(X+Z\) also qualifies, another short interval contains at least \(99\%\) of \(Z\). When \(4|X|\le\min(|Y|,|Z|)\), sums from these two large subsets lie in an interval of length at most \(1500|Y||Z|/2999\). The remaining pairs contribute at most \(0.02|Y||Z|\) extra sums. Thus \(Y,Z\) cannot also qualify. Translates may wrap around zero throughout. [Row count](Green33ConcentratedIntervalRows.lean) · [Separated triangle](Green33SeparatedIntervalTriangle.lean)

Make a graph on the elements of \(A\), joining two elements if their parts qualify. A part cannot qualify with itself. In any clique choose a smallest part of size \(s\). At most one clique member has part size at least \(4s\). The other part sizes meet at most three consecutive dyadic octaves. At \(k^2\le3N\), small parts in each octave split into 1000 narrow size ranges. In a given range, enlarge every eligible interval to a common length and apply the earlier Fourier cut. Its two sides give at most two clique members per range. There are at most 256 parts larger than \(k/256\), hence each clique has at most \(3\cdot1000\cdot2+256+1=6257\) members. [Size ranges and cuts](Green33IntervalBandCuts.lean) · [Three-octave count](Green33LocalIntervalPalette.lean) · [Clique bound](Green33IntervalCliqueNumber.lean)

Every covered residue is the sum attached to an edge, so \(H\) is at most the edge count. Mathlib's Turán bound for graphs with no clique of size 6258 gives the stated inequality. For \(k^2>3N\), the elementary \(H\le N\) suffices. All intervals have the same underlying unit step 1. The bound permits arbitrarily many lengths, overlapping target intervals and arbitrary shapes of the disjoint input parts. [Turán's theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.html)

## Scope and checks

The earlier notebook result uses load and coverage tolerances of 1/300 and a fixed menu of lengths satisfying a size or divisibility condition. The present bound allows all lengths at tolerance 1/3000. Its common-scale Fourier cut is an input here. For exactly injective covers of complete progressions, the notebook also bounds the union from arbitrary overlapping summands in a bounded menu of directions at the critical size. The tolerance here permits both repeated sums and missing interval residues. [Exact progression rectangles](OVERLAPPING-PROGRESSION-RECTANGLES.md)

Nathanson's account of de Bruijn classifies exact unique additive systems of the nonnegative integers. The present result concerns approximate covers by selected pairs in a finite cyclic group. The OMA reduction by @dogaozden formulates the original normalized size condition as an integer near-equality. [Earlier interval theorem](INTERVAL-SCALE-OBSTRUCTION.md) · [Nathanson](https://arxiv.org/abs/1301.6208) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116452)

Enumeration checked all 21,147 partitions of subsets of \(\mathbb Z/8\mathbb Z\), including 1,696 partitions with several eligible lengths. The separated triangle check also covered 8,712 eligible pairs of neighbors at that order and 40 perturbed large examples. The clean Lean 4.33.1 replay rebuilds 16 modules and checks 47 named axiom reports, including 22 from the twelve new files. The final checkout replay verified ten dependency-closed receipts (36 reports) and freshly rebuilt the six affected modules (11 reports). The separate pinned-source comparison printed four more reports. Each used only standard Lean axioms. The pinned witness comparison checks the full ordinary sumset, positive moduli, frequent quantifier and real normalization. Codex assisted with formalization. [Replay](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33)
