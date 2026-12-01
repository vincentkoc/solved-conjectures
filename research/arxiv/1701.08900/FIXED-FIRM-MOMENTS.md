# Stable matching counts with a fixed number of firms

Let $S$ count stable matchings under independent, uniformly random, complete strict rankings, with $n$ firms and $m$ workers. For fixed $n\ge2$, put $C_n=\binom n2/4$. As $m\to\infty$,
$$\Pr(S>1)=C_n m^{-2}+O_n(m^{-3}),\qquad \Pr(S\ge3)=O_n(m^{-3}).$$
More generally, every fixed $f:\mathbb N\to\mathbb R$ satisfies
$$\mathbb E f(S)=f(1)+\frac{C_n}{m^2}\bigl(f(2)-f(1)\bigr)+O_{n,f}(m^{-3}).$$
In particular, $m^2(\mathbb E[S^2]/(\mathbb E S)^2-1)\to C_n$. The estimates use the original probability measure and both original moment definitions. [Event probabilities](PittelOriginalRareMultiplicity.lean) · [Test functions and remainder](PittelStableCountRemainder.lean) · [Moment ratio](PittelOriginalMomentAsymptotics.lean)

For two firms and every $m\ge2$, $S$ takes values one and two, with $\Pr(S=2)=1/(4m(m-1))$. For any $n\le m$ there is also an exact finite formula. If $k$ worker labels appear among the firms’ $n^2$ top-$n$ slots, the contribution to the numerator of $\mathbb E f(S)$ is $\binom mk c_{n,k}(f)$, where $c_{n,k}$ sums over row injections covering all $k$ labels and averages over their worker preferences. The common denominator is $((m)_n)^n$, with $(m)_n=m(m-1)\cdots(m-n+1)$. [Original finite formulas](PittelOriginalRectangularMoments.lean) · [Two-firm event](PittelStableCountEvents.lean)

A firm in a stable matching must get one of its first $n$ choices. Otherwise an unmatched worker it prefers would block. The top ranks therefore determine all stable matchings once the worker preferences on the used labels are known. With at most two identifications of top-rank slots, a second stable matching requires precisely two firms with their first two choices reversed. The two workers must each prefer the firm that ranks them second. For a prescribed unordered pair of firms the labelled row arrangements at support $n^2-2$ number $(n^2-2)!$, and the required two votes have probability $1/4$. This gives the coefficient $C_n$. Expanding the exact finite formula controls the contribution at the next order. [Rank cutoff](PittelTopRankCutoff.lean) · [Switch criterion](PittelSharpMultiplicityCriterion.lean) · [Unordered pair count](PittelMultiplicityCoefficient.lean) · [Stable matching existence](PittelStableRankExistence.lean)

Pittel’s paper and the two pinned conjectures concern growing firm counts and nearly balanced sides. Tohid Atashbar gives the one-extra-worker counterexample to that bounded moment-ratio conjecture, also resolving the universally quantified near-balanced formulation. The results here fix $n$ and let the worker side grow. The implicit constants depend on $n$ and give no uniform estimate for $m=n+1$. [Pittel](https://arxiv.org/abs/1701.08900) · [Pinned statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1701.08900/SecondMoment.lean) · [Atashbar’s paper](https://hexagonmath.org/pdf/2611.01507v1) · [One extra worker](https://github.com/lefttosolve2/open-math-agents/pull/14797) · [General statement](https://github.com/lefttosolve2/open-math-agents/pull/15561)

## Lean verification

The independent build used Lean 4.33.1, the pinned conjecture file and the 37 notebook modules. All 38 objects passed exact-name kernel replay. The 71 embedded axiom reports, the separate inventory of 175 named declarations and the six reports in the comparison below used only standard Lean axioms. The finite row-pattern argument and its probability estimates are proved within these modules. [Full-profile probability model](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Combinatorics/StableMarriage/Unbalanced.lean)

Replay from the pinned Lake environment with the notebook’s focused runner and module name `PittelOriginalRareMultiplicity`. Compile the following block on those objects for the literal comparisons with the original input, stability predicate, probability measure and moment definitions.

```lean
import PittelOriginalRareMultiplicity

/-! Compare the fixed-firm law with Pittel’s original preference model and moments. -/

set_option pp.fullNames true

open Arxiv.«1701.08900» Arxiv.«1701.08900».RankPatterns
open Filter Asymptotics MeasureTheory StableMarriage.Unbalanced
open scoped Topology

example : (type_of% @Arxiv.«1701.08900».second_moment_one_extra_worker) =
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n+1) ≤ C*(expectedNumStableMatchings n (n+1))^2) := rfl

example : (type_of% @Arxiv.«1701.08900».second_moment) =
    (∀ d : ℕ → ℕ, (∀ n, 1 ≤ d n) → Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 0) →
      ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        secondMomentNumStableMatchings n (n+d n) ≤ C*(expectedNumStableMatchings n (n+d n))^2) := rfl

example (n m : ℕ) : uniformProfile n m = PMF.uniformOfFintype (Profile n m) := rfl

example {n m : ℕ} (p : Profile n m) (μ : Matching n m) : IsStable p μ ↔
    ∀ i j, ¬(μ i≠j ∧ p.firmRank i j<p.firmRank i (μ i) ∧
      ∀ k, μ k=j → p.workerRank j i<p.workerRank j k) := Iff.rfl

example (n m : ℕ) : expectedNumStableMatchings n m =
    ∫ p : Profile n m, (numStableMatchings p:ℝ) ∂(uniformProfile n m).toMeasure := rfl

example (n m : ℕ) : secondMomentNumStableMatchings n m =
    ∫ p : Profile n m, (numStableMatchings p:ℝ)^2 ∂(uniformProfile n m).toMeasure := rfl

example {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(secondMomentNumStableMatchings n m /
      (expectedNumStableMatchings n m)^2-1)) atTop (𝓝 ((n.choose 2:ℝ)/4)) := original_ratio_limit hn

example {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    (fun m : ℕ => (∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-
      f 1-((n.choose 2:ℝ)/4*(f 2-f 1))/(m:ℝ)^2) =O[atTop] (fun m : ℕ => 1/(m:ℝ)^3) :=
  original_remainder hn f

#print axioms Arxiv.«1701.08900».RankPatterns.histogram
#print axioms Arxiv.«1701.08900».RankPatterns.original_two
#print axioms Arxiv.«1701.08900».RankPatterns.original_ratio_limit
#print axioms Arxiv.«1701.08900».RankPatterns.original_remainder
#print axioms Arxiv.«1701.08900».RankPatterns.original_multiple_error
#print axioms Arxiv.«1701.08900».RankPatterns.original_three_bound
```
