# Dyadic copies and the entropy of complementary intervals

Let \(K=[0,1]\setminus\bigcup_j(u_j,u_j+\ell_j)\), where \(0\le\ell_j\le1\). The intervals may overlap. For any real scale \(a\), let \(C(a)\) consist of the centers \(b\in K\) such that \(b+a2^{-n}\in K\) for every \(n\ge0\). If
\[
 \sum_{\ell_j>0}\ell_j\bigl(2+\log_2(1/\ell_j)\bigr)<\infty ,
\]
then \(\lim_{a\to0}|C(a)|=|K|\), where the bars denote Lebesgue measure. In particular, if \(K\) has positive measure, every sufficiently small positive or negative scale admits a dyadic copy. Any positive-measure avoiding set of this form has divergent gap entropy in every such presentation. The theorem includes the ordinary disjoint complementary gaps of a compact set. [Pinned Green 94](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/94.lean)

OpenAI constructed compact positive-measure sets avoiding every affine copy of a geometric progression. Its construction settles the unrestricted measurable-set question. The theorem here gives a quantitative obstruction for proposed avoiding sets and a lower bound for the measure of admissible centers. [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026) · [OpenAI Lean proof](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/MeasureTheory/DyadicAvoidance/Main.lean#L103)

## Finite-scale estimate

For \(t\ge0\), put \(\psi(t,\ell)=\sum_{n\ge0}\min(\ell,t\,2^{-n-1})\). At every real \(a\),
\[
 |K\setminus C(a)|\le |a|+\sum_j \psi(|a|,\ell_j).
\]
The first term accounts for leaving the outer interval. Apart from at most two endpoints of each gap, an invalid center for that gap has a last visit by its translated sequence. A transition between shifts \(s_n,s_{n+1}\) costs at most \(\min(\ell,|s_n-s_{n+1}|)\). Summing these losses works for overlapping gaps and either sign of \(a\). For one interval and its limit translate, the union of the shifted intervals at positive scale \(a\) has measure exactly \(\ell+\psi(a,\ell)\). A decomposition into disjoint intervals gives the corresponding exact formula for an arbitrary monotone chain of left endpoints increasing to a finite limit. Endpoints contribute zero measure.

For \(0\le t\le1\), splitting the sum at \(\lceil\log_2(1/\ell)\rceil\) gives \(\psi(t,\ell)\le\ell(2+\log_2(1/\ell))\) for \(0<\ell\le1\). The separate bound \(\psi(t,\ell)\le t\) gives convergence for each gap. Dominated convergence for the series then gives the limit for centers. Divergent entropy is a necessary condition for avoidance. The estimate makes no sufficiency claim for divergent entropy.

## Verification

The main statements are `Green94CompactSimilarityCriterion.full_measure_limit`, `.dyadic_copies` and `.divergent_of_avoids`. The common finite charge and the exact formula for a single gap are `Green94DyadicGapUnion.loss_bound` and `Green94ExactDyadicSweep.exact`. Use the focused notebook replay on `Green94CompactSimilarityCriterion Green94ExactDyadicSweep` at the documented pin. All seven modules were rebuilt and independently kernel-replayed under their exact names on Lean 4.33.1. All 42 named axiom reports match the development audit and use axioms among `propext`, `Classical.choice` and `Quot.sound`. The canonical comparison expands the original measurable-set theorem type and checks the literal affine inclusion for every natural index. The pinned graph covers 282 source files and 1,410 object components. Exact rational checks covered 432 single-gap equalities and 7,560 two-gap bounds including both orientations. Independent receipt SHA-256 `d8d9f16e694a7e81a9227032e4c1f8dcb55823d09dae4afcf617f2e5b2694acd`.
