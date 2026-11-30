# A conductor bound for predicting the prime theta sum

For a fixed positive integer \(H\), keep the original even rows \(1\le h<p\) with \(|S'(h,p)|>2p/(2H+1)\). Let \(A_H(p)\) be their signed sum divided by \(p\), with the deterministic axis term \(\operatorname{axisWeight}(H)\) subtracted. Write \(T(p)=S(p)/p-\tfrac12\log p-D\), where \(D\) is the limiting mean of the residual. For every \(c<\kappa\), all sufficiently large \(H\), and all \(X\) sufficiently large in terms of \(H\),
\[
 \frac{H}{\pi(X)}\sum_{p\le X\ {\rm prime}}\bigl(T(p)-A_H(p)\bigr)^2>c .
\]
In particular one may take \(c=1.085\). The previously certified constant satisfies \(1.085<\kappa<1.089\). The error of the actual selected rows also contains a nonnegative term from conductors at most \(H\). Its order remains open between this lower bound and the preceding \(O(H^{-2/33})\) upper bound at odd cutoffs. [Original rows and the order of limits](ThetaHardySharpCutoffRisk.lean) · [Fixed-cutoff and budget results](ARBITRARY-ROW-BUDGET-CRITERION.md) · [Earlier constant](FULL-CONDUCTOR-TAIL-CONSTANT.md)

There is an exact benchmark. Give each \(1\le d\le H\) an arbitrary real function \(g_d\) of \(p\bmod d\), and predict \(T(p)\) by \(G(p)=\sum_{d\le H}g_d(p)\). Put \(M=H!\). In the notebook's finite Fourier normalization, \(C_\chi\) is the correlation of \(T\) with the character \(\chi\) on the units modulo \(M\), and \(\widehat G(\chi)\) is the corresponding transform of \(G\). Let \(O_H\) be the total primitive spectral mass above conductor \(H\). Then
\[
 \lim_{X\to\infty}\frac1{\pi(X)}\sum_{p\le X\ {\rm prime}}(T(p)-G(p))^2
  = O_H+\sum_{\substack{\chi\bmod M\\\mathrm{cond}(\chi)\le H}} |C_\chi-\widehat G(\chi)|^2 .
\]
A real additive predictor attains \(O_H\). Thus the minimum limiting error among these fixed predictors is asymptotic to \(\kappa/H\). Arbitrary interactions between the different residue coordinates give a larger model class. The displayed identity quantifies over functions fixed before the prime average. [Exact error](ThetaHardyAdditiveRisk.lean) · [Attained minimum](ThetaHardyOptimalResidues.lean)

Each term of period \(d\) has zero transform at characters whose primitive conductor does not divide \(d\). Conversely, at unit residues, the optimal character sum is the sum over conductors of its separate primitive-character components. Its real part is a real additive predictor. The reciprocal product cutoff for the signed row subtotal also decomposes into separate functions of \(p\bmod d\), \(d\le H\). Its limiting squared error equals that of the actual selected rows, giving the first bound. [Fourier support](ThetaHardyAdditivePeriods.lean) · [Reciprocal decomposition](ThetaHardyReciprocalPeriods.lean) · [Transfer of the error](ThetaHardyReciprocalRisk.lean)

The earlier notebook results identify the full spectral variance, its primitive-conductor tail and the best predictor at a single modulus. Liu and Zhang study moments of individual Hardy sums, and Lägeler studies their continued fractions. Samson Fraser gives an asymptotic formula for the full sum, and Matt Gaiser supplied the accepted Lean proof of Conjecture 4.4. The bounds above concern prediction from the signed large-row subtotal and from residue classes. Codex assisted with the formalization. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Spectral variance](SPECTRAL-VARIANCE.md) · [Single modulus](OPTIMAL-PERIOD-CONSTANT.md) · [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Lägeler](https://doi.org/10.1007/s12188-024-00283-3) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [Canonical predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Fitting after observing the primes

For each \(X\), allow the tables \(g_d\) to depend on all the observed \(S(p)\) with \(p\le X\). The empirical minimum exists at every \(X\). For fixed \(H\) it still converges to \(O_H\). Thus for every \(c<\kappa\), all sufficiently large \(H\), then all sufficiently large \(X\), every fitted table has mean-square error greater than \(c/H\). [Empirical minimum](ThetaRefittedResidueRisk.lean) · [Finite attainment](ThetaRefittedTrainingSpace.lean)

There is a stability statement about the actual predictions. If the fitted error differs from the minimum by \(o(1)\) as \(X\to\infty\), the resulting additive predictions converge uniformly on **all** integers coprime to \(H!\) to the fixed real optimal predictor above. Individual tables can represent the same prediction in different ways. [Uniform convergence on unit classes](ThetaRefittedPrediction.lean)

At fixed \(H\), the sample weights in the unit classes modulo \(H!\) tend to \(1/\varphi(H!)\), and the first moments of the centered statistic have limits. Discarding primes dividing \(H!\) gives a lower bound even for tables assigned large values at those primes. The remaining error is a quadratic polynomial in the class predictions. Subtract \(1-t\) times its limiting polynomial for \(0<t<1\). The coefficient of each squared prediction is eventually positive. Completing the squares gives a uniform lower bound, and taking \(t\downarrow0\) puts it inside the empirical optimization. The midpoint identity controls the squared difference between near-optimal predictions; the positive frequencies of the finitely many unit classes give uniform stability. [Unit-cell identity](ThetaRefittedDesign.lean) · [Uniform quadratic estimate](ThetaRefittedQuadraticRisk.lean)

## Kernel replay

Lean 4.33.1 checked 33 modules in fresh kernel processes, including all new sources, the pinned DeepMind statement, fifteen external PNT modules and all three documented bridges. Signed predecessor replay receipts matched source, object and transitive imports for 394 further notebook modules. The closure covers 408 notebook sources and 1136 distinct standard-only axiom reports. The canonical source and its 281 transitive FC imports matched the pinned Git blobs. Four upstream objects affected by a later FC change had independent rebuild and kernel receipts at the pin.

## Ordinary-prime specialization

The following declarations supply the arithmetic-progression hypothesis from the independently replayed Wiener proof. [Source and reproduction instructions](NATURAL-PRIME-MEAN.md)

### ThetaHardyConductorRiskSource

```lean
import ThetaHardySharpCutoffRisk
import ThetaHardyOptimalResidues
import ThetaPNTCorollaries

/-! The conductor cutoff and the original Hardy rows over ordinary primes, using Wiener's progression theorem. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyConductorRiskSource
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyConductorProjection (omitted)
open ThetaHardyAdditiveRisk (penalty)
open ThetaHardyOptimalResidues (errors)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaNaturalPrimeMeans (primeMean)
open ThetaConductorModelMean (coefficient)
open ThetaHardySignedTailMesh (axisWeight)
open ThetaHardyExtremeCutoff (extreme)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaPNTCorollaries (progression_mangoldt)

theorem original {c : ℝ} (hc : c<coefficient) :
    ∀ᶠ h : ℕ in atTop,∀ᶠ X : ℕ in atTop,c<(h:ℝ)*primeMean (fun p =>
      ((S p:ℝ)/p-Real.log p/2-diagonalConstant-(signedRows p (extreme p h)/(p:ℝ)-axisWeight h))^2) X :=
  ThetaHardySharpCutoffRisk.original progression_mangoldt hc

theorem numerical : ∀ᶠ h : ℕ in atTop,∀ᶠ X : ℕ in atTop,1085/1000<(h:ℝ)*primeMean (fun p =>
    ((S p:ℝ)/p-Real.log p/2-diagonalConstant-(signedRows p (extreme p h)/(p:ℝ)-axisWeight h))^2) X :=
  original ThetaConductorTailCertificate.original.1

theorem exact {h : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic h g) :
    Tendsto (primeMean (fun p => ((S p:ℝ)/p-Real.log p/2-diagonalConstant-bank h g p)^2)) atTop
      (𝓝 (omitted h+penalty h g)) :=
  ThetaHardyAdditiveRisk.exact_risk hg progression_mangoldt

theorem minimum : (∀ h,IsLeast (errors h) (omitted h)) ∧
    Tendsto (fun h : ℕ => (h:ℝ)*omitted h) atTop (𝓝 coefficient) :=
  ⟨fun h => ThetaHardyOptimalResidues.least h progression_mangoldt,
   ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance progression_mangoldt).1⟩

end Arxiv.«2501.03234».ThetaHardyConductorRiskSource
#print axioms Arxiv.«2501.03234».ThetaHardyConductorRiskSource.original
#print axioms Arxiv.«2501.03234».ThetaHardyConductorRiskSource.numerical
#print axioms Arxiv.«2501.03234».ThetaHardyConductorRiskSource.exact
#print axioms Arxiv.«2501.03234».ThetaHardyConductorRiskSource.minimum
```

### ThetaRefittedResidueSource

```lean
import ThetaRefittedPrediction
import ThetaRefittedTrainingSpace
import ThetaPNTCorollaries

/-! Empirical refitting and uniform prediction stability for ordinary primes. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedResidueSource
open ThetaHardyConductorProjection (omitted)
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyAdditiveRisk (component)
open ThetaRefittedResidueRisk (risk fitted)
open ThetaConductorModelMean (coefficient)
open ThetaPNTCorollaries (progression_mangoldt)

theorem attained (h X : ℕ) : ∃ g,periodic h g ∧ risk h X g=fitted h X := by
  obtain ⟨g,hg,lo⟩ := ThetaRefittedTrainingSpace.minimum h X ThetaLevelCoefficients.centered
  refine ⟨g,hg,le_antisymm (le_csInf (ThetaRefittedResidueRisk.nonempty h X) ?_)
    (csInf_le (ThetaRefittedResidueRisk.bounded h X) ⟨g,hg,rfl⟩)⟩
  rintro _ ⟨k,hk,rfl⟩
  exact lo k hk

theorem original (h : ℕ) : Tendsto (fitted h) atTop (𝓝 (omitted h)) :=
  ThetaRefittedResidueRisk.original h progression_mangoldt

theorem scaled {c : ℝ} (hc : c<coefficient) :
    ∀ᶠ h : ℕ in atTop,∀ᶠ X : ℕ in atTop,∀ g,periodic h g → c<(h:ℝ)*risk h X g := by
  have tail := ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance progression_mangoldt).1
  filter_upwards [tail.eventually_const_lt hc] with h bound
  have lim := (original h).const_mul (h:ℝ)
  filter_upwards [lim.eventually_const_lt bound] with X fit
  intro g hg
  have le : fitted h X≤risk h X g := csInf_le (ThetaRefittedResidueRisk.bounded h X) ⟨g,hg,rfl⟩
  exact fit.trans_le (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))

theorem stable {h : ℕ} {g : ℕ → ℕ → ℕ → ℝ} (per : ∀ X,periodic h (g X))
    (near : Tendsto (fun X => risk h X (g X)-fitted h X) atTop (𝓝 0)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop,∀ p,p.Coprime h.factorial → |bank h (g X) p-bank h (component h) p|<ε :=
  ThetaRefittedPrediction.uniform progression_mangoldt per near he

end Arxiv.«2501.03234».ThetaRefittedResidueSource
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueSource.attained
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueSource.original
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueSource.scaled
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueSource.stable
```
