# Exactly which row budgets recover the prime theta residual

Write \(R(p)=S(p)/p-\tfrac12\log p\). There is one function \(g:\mathbb N\to\mathbb R\) such that, for every budget \(B:\mathbb N\to\mathbb N\), the following are equivalent.

1. For every fixed \(b\), the proportion of primes \(p\le X\) with \(B(p)<b\) tends to zero, with denominator \(\pi(X)\).
2. There are sets \(A_p\) of at most \(B(p)\) original even indices \(1\le h<p\) with
   \[
   \lim_{X\to\infty}\frac1{\pi(X)}
   \sum_{p\le X\ {\rm prime}}\left(R(p)-g(|A_p|)-\frac1p\sum_{h\in A_p} S'(h,p)\right)^2=0 .
   \]

The pointwise budget holds also on the exceptional primes. The construction uses a predetermined schedule of magnitude cutoffs. At a prime it takes the rows above the scheduled cutoff, or the empty set when the count fails its check. Its selection rule uses the row magnitudes, cardinality and budget. The proof supplies the schedule existentially and gives no effective threshold. Positivity at every odd prime remains open. [Exact criterion in the canonical sum](ThetaHardyBudgetCriterion.lean) · [Budgeted selection](ThetaHardyBudgetSelection.lean) · [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Fixed cutoffs and their risk

For \(H=2j+1\), let \(k_H\) count the positive, odd, coprime pairs \((u,b)\) satisfying \(ub\le H\). These cardinalities strictly increase with \(j\), since every new odd height adds its own axis pair. Put \(g(0)=0\) and \(g(k_H)=d-a_H\), where \(d\) is the second-order divisible-diagonal constant and \(a_H=\sum_{1\le u\le H,\ u\ {\rm odd}}1/u\). Values at the other counts play no role in this selector. The threshold is \(2p/(2H+1)\) on \(|S'(h,p)|\). [Count correction](ThetaHardyBudgetCounts.lean) · [Signed Farey subtotal](ThetaHardySignedTailApproximation.lean)

At each fixed positive \(H\), the limiting prime mean-square error of this subtotal normalized by \(p\) and centered by \(d-a_H\) is exactly \(\|F-F_H\|_{L^2}^2\). Here \(F\) is the centered residual in profinite Haar space and \(F_H\) is its reciprocal hyperbola truncated at product \(H\). For odd \(H\), this risk is strictly positive and at most \(D H^{-2/33}\) for an absolute \(D\). At fixed odd \(H\) the same limiting risk holds when a diverging budget can force the selector to return the empty set. That clipping happens on a set of prime density zero, and its change in the normalized prediction is bounded at fixed \(H\). [Canonical-to-Haar comparison](ThetaHardyFixedBudgetModel.lean) · [Exact squared error](ThetaHardyFixedBudgetRisk.lean) · [Clipped risk](ThetaHardyClippedBudgetRisk.lean) · [Power-saving estimate in Haar space](ThetaHardyEndpointPowerSaving.lean)

For stage \(j\), choose an odd cutoff whose limiting squared error is below \(2^{-j}\). Choose \(N_j\) beyond which its actual prime mean-square error is at most \(2^{-j}\). At \(p\) take the greatest available stage \(j\le p\) with \(N_j\le p\), using stage zero as fallback. For \(X\ge p\), any contributing positive stage has \(N_j\le X\), so all stages \(j\ge J\) together cost at most \(\sum_{j\ge J}2^{-j}\) in the prime mean. The finitely many small primes at earlier stages give vanishing mean. Conversely, mean-square recovery implies recovery in prime density, and the bounded-row obstruction forces the selected count to diverge there. [Deterministic schedule](ThetaHardyBudgetSchedule.lean) · [Application to rows](ThetaHardyDivergingBudget.lean) · [Bounded-row obstruction](BOUNDED-ROW-OBSTRUCTION.md)

The preceding sparse-reconstruction estimate uses a specified double-logarithmic cutoff. Liu and Zhang study moments across numerators, and Lägeler studies individual Hardy sums via continued fractions. The present criterion quantifies over budget growth rates and measures error for the aggregate at the same prime. Codex assisted with the formalization. [Earlier explicit cutoff](SPARSE-HARD-CUTOFF-RECONSTRUCTION.md) · [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Lägeler](https://doi.org/10.1007/s12188-024-00283-3) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA harmonic block](https://github.com/lefttosolve2/open-math-agents/pull/6519) · [Left to Solve](https://lefttosolve.com/api/solved)

## Kernel replay

Lean 4.33.1 checked 44 modules in fresh kernel processes, including all new sources, the pinned DeepMind statement, fifteen external PNT modules and both documented bridges. Signed predecessor replay receipts matched source, object and transitive imports for 454 further notebook modules. The closure covers 480 notebook sources and 1264 distinct standard-only axiom reports. The canonical source and its 281 transitive FC imports matched the pinned Git blobs. Four upstream objects affected by a later FC change had independent rebuild and kernel receipts at the pin.

## Ordinary-prime specialization

The following adapter supplies the progression prime number theorem used in the prime estimates. [Wiener proof, immutable source and replay instructions](NATURAL-PRIME-MEAN.md)

```lean
import ThetaHardyBudgetCriterion
import ThetaPNTCorollaries

/-! The original row-budget criterion with the progression input supplied by Wiener's prime number theorem. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBudgetSource
open ThetaHardyPrimeDensityFilter (ordinary)
open ThetaNaturalPrimeMeans (primeMean)
open ThetaSignedRowRemainder (evenRows)
open ThetaHardyBudgetCriterion (discrepancy)
open ThetaHardyBudgetCounts (height)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaHardyEndpointDenominators (endpoint)

theorem original (B : ℕ → ℕ) : Tendsto B ordinary atTop ↔ ∃ A : ℕ → Finset ℕ,
    (∀ p,A p⊆evenRows p ∧ (A p).card≤B p) ∧
    Tendsto (primeMean (fun p => (discrepancy A p)^2)) atTop (𝓝 0) :=
  ThetaHardyBudgetCriterion.original ThetaPNTCorollaries.progression_mangoldt B

theorem schedule {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) :
    ∃ s : ℕ → ℕ,Tendsto s atTop atTop ∧
      Tendsto (primeMean (fun p => (ThetaHardyBudgetSelection.actual B (s p) p)^2)) atTop (𝓝 0) :=
  ThetaHardyDivergingBudget.schedule ThetaPNTCorollaries.progression_mangoldt grow

theorem fixed_cutoff {h : ℕ} (positive : 0<h) :
    Tendsto (primeMean (fun p => (ThetaHardyFixedBudgetModel.error h p)^2)) atTop (𝓝 (‖cutoff h-endpoint‖^2)) :=
  ThetaHardyFixedBudgetRisk.original ThetaPNTCorollaries.progression_mangoldt positive

theorem risk : ∃ D : ℝ,0<D ∧ ∀ j : ℕ,
    0<‖cutoff (height j)-endpoint‖^2 ∧ ‖cutoff (height j)-endpoint‖^2≤D*(height j:ℝ)^(-(2/33:ℝ)) := by
  obtain ⟨D,d,h⟩ := ThetaHardyBudgetCriterion.bound
  exact ⟨D,d,fun j => ⟨ThetaHardyBudgetCriterion.positive ThetaPNTCorollaries.progression_mangoldt j,h j⟩⟩

end Arxiv.«2501.03234».ThetaHardyBudgetSource
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSource.original
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSource.schedule
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSource.fixed_cutoff
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSource.risk
```
