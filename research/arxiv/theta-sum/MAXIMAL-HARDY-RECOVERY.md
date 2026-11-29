# Uniform reconstruction of the prime theta sum from Hardy moments

## Kernel replay

Lean 4.33.1 checked 44 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 454 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 480 notebook sources and 1317 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Let \(P_{k,d}(p)\) be the binomial predictor of \(S(p)/p\) using the signed canonical row moments of degrees \(d,2d,\ldots,kd\) at the same prime, with \(k\ge1\), \(d>0\). Set \(\alpha=1/33\) and \(B(k,t)=\prod_{j=1}^k j/(j+t)\). There is an absolute constant \(C>0\) such that the limiting prime mean square of \(S(p)/p-P_{k,d}(p)\) lies in \((0,C B(k,\alpha/d)^2]\). On each reduced progression \(c\bmod q\) the class-normalized mean square lies in \((0,\varphi(q)C B(k,\alpha/d)^2]\), with the same \(C\) for all \(q,c,k,d\). The limit first sends the prime cutoff to infinity at fixed \(q,c,k,d\). [Original sum and progressions](ThetaHardyMaximalPrimeRecovery.lean) · [Predictor definition](ODD-MOMENT-RECONSTRUCTION.md) · [Pinned canonical sum and rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

The prime bound also controls the worst error when choosing among several predictors. Fix \(0<b<2/99\) and any finite list of pairs \((k_i,d_i)\). For each prime form
\[
 Z(p)=\max_i\frac{|S(p)/p-P_{k_i,d_i}(p)|}{2^b B(k_i,b/d_i)}.
\]
The ordinary prime mean of \(Z(p)^3\) has a finite limit at most \(C_b\). The constant is independent of the list, its length, its orders and its spacings. On each fixed reduced class \(c\bmod q\), for every \(\varepsilon>0\) and all sufficiently large cutoffs \(X\), the class-normalized fraction of primes with \(Z(p)\ge t\) is at most \((\varphi(q)C_b+\varepsilon)/t^3\) simultaneously for every real \(t>0\). Thus one may select an index after observing the prime's data. The list is fixed before taking the prime cutoff limit, and the cutoff beyond which the estimate holds may depend on it. [Joint law of the errors](ThetaHardyFamilyLaw.lean) · [Cubic mean](ThetaHardyFamilyRisk.lean) · [Progression tails](ThetaHardyFamilyPrimeTails.lean)

Write \(\eta=d/\log(k+1)\). For each integer \(r\ge1\), there is a constant \(C_r>0\) such that the same classwise prime mean square is at most \(\varphi(q)C_r\eta^{2r}\) for *all* \(k\ge r\) and \(d>0\). In particular, if \(k\to\infty\) and \(\eta\to0\), recovery is faster than any fixed algebraic power of \(\eta\) in this iterated prime mean square. The [spacing criterion](HARDY-SPACING-THRESHOLD.md) gives the converse for convergence to zero. The [prime cutoff crossover](HARDY-DEGREE-CROSSOVER.md) explains the effect of changing the order of limits. [All-order risk](ThetaHardyUniformPrimeRisk.lean)

For the Haar model on the profinite units, let \(T_N\) denote the exact cutoff to product indices \(ub\le N\). Write \(F\) for the centered residual corresponding to \(S(p)/p-\frac12\log p-D\), where \(D\) is its global centering constant, and \(Y_{k,d}\) for the corresponding centered predictor. For each \(0<b<2/99\) there is a nonnegative random coefficient \(A_b\), with \(\int A_b^3<\infty\), such that almost surely, simultaneously in every \(N,k\ge1\) and real \(d>0\),
\[
 |T_N-F|\le A_b N^{-b},\qquad |Y_{k,d}-F|\le 2^b A_b B(k,b/d).
\]
For each fixed \(r\ge1\) the predictor error is also at most \(A_b C_{b,r}\eta^r\) whenever \(k\ge r\). One full-measure set works for every recovering schedule, including a spacing selected as a function of the profinite unit. The prime mean squares above concern fixed sampling rules at each prime cutoff. [Maximal cutoff estimate](ThetaHardyMaximalRate.lean) · [Simultaneous schedules](ThetaHardySimultaneousRecovery.lean)

The extra pointwise control comes from the increments. At index \(n\) their size is at most \(2\tau(n)/n\), where \(\tau\) is the divisor count. If \(E_n=T_n-F\), then the variation of \(|E_n|^3\) between successive indices is bounded by twice the increment times \(E_n^2+E_{n+1}^2\). The known \(L^2\) saving \(\|E_n\|_2=O(n^{-\alpha})\) makes the variation summable after weighting by \(n^{3b}\), whenever \(3b<2\alpha\). Telescoping to a subsequence converging almost surely gives an integrable majorant for \(\sup_n n^{3b}|E_n|^3\). [Divisor bound for increments](ThetaHardyProductIncrements.lean) · [Weighted energy](ThetaHardyCutoffEnergy.lean) · [Cubic variation](ThetaHardyCutoffVariation.lean) · [Telescoping argument](ThetaHardyMaximalCutoff.lean)

For the explicit product, the mass on layer \(n\) is the integral of \(k(1-u)^{k-1}\) over \([(n+1)^{-d},n^{-d}]\). On that interval \(u^{b/d}\le n^{-b}\le2^b u^{b/d}\). The resulting beta integral is \(B(k,b/d)\). The comparison acts both on pointwise cutoff errors and directly on the Haar \(L^2\) errors, where the full exponent \(b=\alpha\) is available. For the bounds at arbitrary integer order, partition \(k\) into groups and sum the corresponding binomial loss on geometric blocks. The scalar beta integral is classical. Fraser gives the prime asymptotic for the canonical sum, and Matt Gaiser supplied the accepted OMA proof of the pinned eventual-growth assertion. The bounds here quantify recovery from a finite menu of moment predictors. Codex assisted with proof and formalization. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) [Finite beta comparison](ThetaHardyBetaEnvelope.lean) · [Transfer](ThetaHardyBetaReconstruction.lean) · [Uniform binomial loss](ThetaHardyUniformLoss.lean) · [Euler beta integral](https://dlmf.nist.gov/5.12#E1) · [Source paper](https://arxiv.org/abs/2501.03234) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Ordinary-prime specialization

The product-cutoff and maximal estimates hold directly for Haar measure. The prime means in the following declarations use the [verified Wiener progression theorem](NATURAL-PRIME-MEAN.md).

```lean
import ThetaHardyFamilyPrimeTails
import ThetaPNTCorollaries

/-! The original limiting prime mean squares satisfy the explicit beta-product estimate on every reduced progression. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMaximalRecoveryPNT
open ThetaDyadicLaw ThetaHardyEndpointPowerSaving ThetaHardyBetaMass ThetaHardyBinomialResidual ThetaNaturalPrimeMeans
open ThetaHardySpacingRisk ThetaHardyDegreeSpacing ThetaHardyFamilyLaw ThetaHardyFamilyRisk ThetaHardyFamilyPrimeTails

theorem original : ∃ C : ℝ,0<C ∧ ∀ (k : ℕ),0<k → ∀ (d : ℝ),0<d →
    ∃ v : ℝ,0<v ∧ v≤C*(mass k (saving/d))^2 ∧
      Tendsto (primeMean (fun p => discrepancy k d p^2)) atTop (𝓝 v) :=
  ThetaHardyMaximalPrimeRecovery.original ThetaPNTCorollaries.progression_mangoldt

theorem classes : ∃ C : ℝ,0<C ∧ ∀ (k : ℕ),0<k → ∀ (d : ℝ),0<d →
    ∀ (q r : ℕ),0<q → r<q → r.Coprime q → ∃ v : ℝ,0<v ∧ v≤q.totient*(C*(mass k (saving/d))^2) ∧
      Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 v) :=
  ThetaHardyMaximalPrimeRecovery.classes ThetaPNTCorollaries.progression_mangoldt

theorem all_orders (r : ℕ) (hr : 0<r) : ∃ C : ℝ,0<C ∧ ∀ k : ℕ,r≤k → ∀ d : ℝ,0<d →
    ∀ q c : ℕ,0<q → c<q → c.Coprime q → risk q c k d≤q.totient*(C*spacing k d^(2*r)) :=
  ThetaHardyUniformPrimeRisk.classes ThetaPNTCorollaries.progression_mangoldt r hr

theorem family {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (K : Fin n → ℕ) (d : Fin n → ℝ), (∀ i,0<K i) → (∀ i,0<d i) →
      let Z := maximum K d (fun i => weight b (K i) (d i))
      ∃ v : ℝ,0≤v ∧ v≤C ∧ Tendsto (primeMean (fun p => Z p^3)) atTop (𝓝 v) :=
  moments hb h ThetaPNTCorollaries.progression_mangoldt

theorem tails {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (K : Fin n → ℕ) (d : Fin n → ℝ), (∀ i,0<K i) → (∀ i,0<d i) →
      ∀ q r : ℕ,0<q → r<q → r.Coprime q → ∀ ε : ℝ,0<ε →
        let Z := maximum K d (fun i => weight b (K i) (d i))
        ∀ᶠ X : ℕ in atTop,∀ t : ℝ,0<t → fraction q r Z t X≤(q.totient*C+ε)/t^3 :=
  ThetaHardyFamilyPrimeTails.uniform hb h ThetaPNTCorollaries.progression_mangoldt

#print axioms family
#print axioms tails
#print axioms original
#print axioms classes
#print axioms all_orders
end Arxiv.«2501.03234».ThetaHardyMaximalRecoveryPNT
```
