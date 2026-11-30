# When a prescribed family tiles with a random set

Let \(G\) be a finite group of order \(ab\), and choose \(B\) uniformly from its \(b\)-element subsets. Before sampling, fix a family \(\mathcal D\) of \(a\)-element subsets. A choice \(A\in\mathcal D\) succeeds when \(B+A=G\). Since \(|B||A|=|G|\), every element then has exactly one representation. The order of the summands matters in a noncommutative group. [Literal covering event](exact-tiling-menus/Green51ExactTilingMenus.lean)

As \(a,b\to\infty\), if \(\log(1+|\mathcal D|)\le(1-\varepsilon)b\) for a fixed \(\varepsilon>0\), then the success probability is eventually at most \(e^{-\varepsilon b/2}\). The exponential rate one is attainable. There are abelian groups and explicit families of coordinate subgroups with \(\log(1+|\mathcal D|)/b\to1\) for which success tends to one. These examples let the ambient dimension grow. [Universal estimate](exact-tiling-menus/Green51TilingMenuRates.lean) · [Attaining families](exact-tiling-menus/Green51CriticalTilingBudgets.lean)

For a fixed nonempty \(A\), at most \(\binom bj a^j\) sets of \(j\) centers give disjoint left translates. Given \(j\) such centers, translate one fixed element of \(A\) by each prospective new center. These images lie outside the \(ja\) occupied places. Double-counting extensions gives the bound by induction. At \(j=b\) each summand has at most \(a^b\) exact complements. Equality holds for \(H\times\{0\}\) in \(H\times K\), with \(|H|=a, |K|=b\), since every graph of a function \(K\to H\) is a complement. The counting bound is also the balanced case of Zykov’s clique theorem applied to the graph of disjoint translates. [Packing count](exact-tiling-menus/Green51TranslatePackingCounts.lean) · [Equality example](exact-tiling-menus/Green51TilingTransversals.lean) · [Zykov, 1949](https://www.mathnet.ru/eng/sm5974)

For a group \(X\) of order \(b\), use the kernels of the \(L\) coordinate projections \(X^L\to X\). A successful coordinate takes all \(b\) values on the sample. Write \(C_{b,L}\) for the number of successful \(b\)-sets. Counting arrays with independent columns, then forgetting the order of the sampled rows, gives the exact identity
\[
 b!\,C_{b,L}+(b^b-b!)^L=(b^b)^L.
\]
The probability of a bijective column for independent draws is \(q_b=b!/b^b\sim\sqrt{2\pi b}\,e^{-b}\), the same factor used in classical color-coding. A bijective column already forces distinct rows. For \(L\ge3\), the probability that the rows are distinct tends to one as \(b\to\infty\). This transfers the independent-column calculation to uniform subsets. [Exact count](exact-tiling-menus/Green51IndependentCoverCoordinates.lean) · [Distinct-draw correction](exact-tiling-menus/Green51CoordinateCoverAmplitude.lean) · [Alon, Yuster and Zwick](https://csaws.cs.technion.ac.il/~hadas/Seminar/Papers/Color_coding.pdf)

For \(Lq_b\to c\ge0\) the success probability tends to \(1-e^{-c}\), while \(Lq_b\to\infty\) gives probability tending to one. In particular, \(L=\lfloor c/q_b\rfloor+3\) realizes each finite critical parameter and \(L=\lfloor b/q_b\rfloor+3\) realizes the rate-one example above. [Critical window](exact-tiling-menus/Green51ExactTilingTransition.lean) · [Stirling prefactor](exact-tiling-menus/Green51PermutationHitRate.lean)

Finite enumeration checked 5,510 packing inequalities in cyclic groups, a binary cube and the symmetric group on three letters. It also compared the coordinate formula with exhaustive counts on 640,361 distinct samples. These statements concern exact tilings at \(|A||B|=|G|\). Green 51’s worst-case affine-dimension problem and Green 39’s unrestricted translate-cover problem remain open.

Independent qualification checked 16 notebook source hashes and 19 kernel objects. There were 0 prior dependency-closed receipts and 19 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 69 new declarations and 69 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ExactTilingMenus
~~~
