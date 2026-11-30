# Two residue coordinates attain the full lcm prediction rate

Let \(T(p)=S(p)/p-\frac12\log p-D_0\), where \(D_0\) is the limiting mean of the uncentered residual. For each \(1\le a,b\le H\), choose an arbitrary real table \(g_{a,b}\) of the two residues \(p\bmod a,p\bmod b\). Predict \(T(p)\) by the sum of these tables. For fixed \(H\), the best limiting squared error in the ordinary prime mean is attained. Call it \(E_2(H)\). Even taking the infimum over the tables **after** observing every \(S(p)\) for \(p\le X\) gives the same limit as \(X\to\infty\). As \(H\to\infty\),
\[
   H\log H\,E_2(H)\longrightarrow D,\qquad 3.145<D<3.165 .
\]
The one-coordinate additive optimum is \(E_1(H)\sim\kappa/H\). More precisely, \((\log H)E_2(H)/E_1(H)\to D/\kappa\). The constants \(D,\kappa\) come from the earlier full-period and primitive-conductor calculations. [Sample-dependent and limiting fits](ThetaPairwiseOptimalFits.lean) · [Comparison](ThetaPairwiseRiskComparison.lean) · [One-coordinate result](HARDY-CONDUCTOR-RISK.md) · [Full-period constant](OPTIMAL-PERIOD-CONSTANT.md)

Write \(M=\operatorname{lcm}(1,\ldots,H)\), \(E(M)\) for the optimal error allowing **arbitrary** functions of \(p\bmod M\), and \(O_T\) for the total primitive spectral mass above conductor \(T\). For every \(H\ge1\),
\[
   0\le E_2(H)-E(M)\le O_{H\lfloor\sqrt H\rfloor}.
\]
The upper bound is \(O(H^{-3/2})\), by the previously certified full-conductor tail. In particular \(E_2(H)/E(M)\to1\). This compares pairwise tables with all interactions among the \(H\) residues. [Finite comparison](ThetaPairwiseCapturedConductors.lean) · [Negligible remainder at the lcm scale](ThetaPairwiseRiskScale.lean) · [Conductor tail](FULL-CONDUCTOR-TAIL-CONSTANT.md)

A character is available to a pair exactly when its primitive conductor divides \(\operatorname{lcm}(a,b)\). Joint periodicity at that modulus is equivalent to reading the two residue coordinates, including for noncoprime \(a,b\). The optimal predictor assigns each available primitive-character term to one witnessing pair and takes the real part. Positive limiting frequencies in every unit class allow the same lower bound under sample-dependent refitting. [Two-residue representation](ThetaPairwiseLookupTables.lean) · [Fourier support](ThetaPairwiseResidueTables.lean) · [Real optimizer](ThetaPairwiseProjection.lean)

To see why pairs suffice, take \(q\mid M\) with \(q\le H\lfloor\sqrt H\rfloor\) and put \(L=\lfloor\sqrt H\rfloor\). Each maximal prime power dividing \(q\) is at most \(H\). For \(q>H\), take one such power at least \(L\) if possible. Otherwise multiply distinct prime-power factors until their product first reaches \(L\). The product is at most \(L^2\le H\), and the complementary factor is at most \(q/L\le H\). These factors are coprime, so their two residues capture the full conductor \(q\). Only the remaining larger conductors can improve on pairwise prediction. [Factor partition](ThetaPairwiseConductorSplit.lean) · [Missing Fourier modes](ThetaPairwiseFourierLoss.lean)

## How much error remains

Put \(\Delta_H=E_2(H)-E(M)\). For some \(c>0\), at all sufficiently large \(H\),
\[
 \frac{c}{H^{3/2}(\log H)^3}<\Delta_H .
\]
Together with the upper bound above, this gives \(\Delta_H=H^{-3/2+o(1)}\). The formal statement uses \(x=\lfloor\sqrt H\rfloor\): \(c<(x\log x)^3\Delta_H\) eventually, while \(Hx\Delta_H<C\) eventually for every \(C>\kappa\). The inequalities leave a factor of order \((\log H)^3\) between the lower and upper bounds. [Two-sided bounds](ThetaThreePrimeInteractionGap.lean)

For \(x=\lfloor\sqrt H\rfloor\), take one prime from each of \((x,2x],(2x,4x],(4x,8x]\). At large \(H\), all three divide \(M\), and any two have product greater than \(H\). A pair of integers at most \(H\) cannot have all three primes in its lcm. The products are distinct by unique factorization and the disjoint windows. Each product \(q\) carries at least \(c_0/q^2\) in exact-conductor theta energy. The three prime counts are asymptotic to \(x/\log x,2x/\log x,4x/\log x\), while \(q\le64x^3\). Summing these missing energies gives the lower bound. [Packing obstruction](ThetaThreePrimePacking.lean) · [Distinct conductors](ThetaDyadicTripleConductors.lean) · [Finite prime-count bound](ThetaThreePrimeGapWindow.lean) · [Earlier odd-conductor energy](ThetaAllConductorEnergy.lean)

The statistic is the signed double sum at the same prime denominator from Berndt, Bhat, Meyer, Xie and Zaharescu. The fit uses the ordinary prime mean with denominator \(\pi(X)\), taking \(X\to\infty\) first at fixed \(H\). Samson Fraser gives an asymptotic formula for the full sum, and Matt Gaiser supplied the accepted Lean proof of Conjecture 4.4. The prediction rates above quantify the information in pairs of residue classes. Codex assisted with the formalization. [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Kernel replay

Lean 4.33.1 checked 54 modules in fresh kernel processes, including all new sources, the pinned DeepMind statement, fifteen external PNT modules and all three documented bridges. Signed predecessor replay receipts matched source, object and transitive imports for 168 further notebook modules. The closure covers 203 notebook sources and 722 distinct standard-only axiom reports. The canonical source and its 281 transitive FC imports matched the pinned Git blobs. Four upstream objects affected by a later FC change had independent rebuild and kernel receipts at the pin.

## Ordinary-prime specialization

The progression input comes from the replayed Wiener theorem. [Source pins and instructions](NATURAL-PRIME-MEAN.md)

### ThetaPairwiseThetaSource

```lean
import ThetaPairwiseRiskComparison
import ThetaPairwiseLookupTables
import ThetaPredictionConstantCertificate
import ThetaPNTCorollaries

/-! Pairwise prediction of the original centered theta sum over ordinary primes. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairwiseThetaSource
open ThetaPairwiseResidueTables (periodic model level)
open ThetaPairwiseFourierLoss (floorRisk)
open ThetaPairwiseOptimalFits (fitted)
open ThetaPairwiseProjection (component)
open ThetaHardyConductorProjection (omitted)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaNaturalPrimeMeans (primeMean)
open ThetaConductorModelMean (coefficient)
open ThetaPrimeDivisibleMass (constantSum)
open ThetaDisjointPrimeCofactors (missing)
open ThetaPNTCorollaries (progression_mangoldt)

theorem original (h : ℕ) :
    Tendsto (primeMean (fun p => ((S p:ℝ)/p-log p/2-diagonalConstant-model h (component h) p)^2)) atTop
      (𝓝 (floorRisk h)) ∧ Tendsto (fitted h) atTop (𝓝 (floorRisk h)) :=
  ⟨ThetaPairwiseProjection.attained h progression_mangoldt,ThetaPairwiseOptimalFits.fitted_limit h progression_mangoldt⟩

theorem sharp : 3145/1000<constantSum ∧ constantSum<3165/1000 ∧
    Tendsto (fun h : ℕ => ((h:ℝ)*log h)*floorRisk h) atTop (𝓝 constantSum) :=
  ⟨ThetaPredictionConstantCertificate.original.1,ThetaPredictionConstantCertificate.original.2,
    ThetaPairwiseOptimalFits.original progression_mangoldt⟩

theorem compare :
    Tendsto (fun h : ℕ => log h*floorRisk h/omitted h) atTop (𝓝 (constantSum/coefficient)) ∧
    Tendsto (fun h : ℕ => floorRisk h/missing (level h)) atTop (𝓝 1) :=
  ⟨ThetaPairwiseRiskComparison.additive progression_mangoldt,ThetaPairwiseRiskComparison.unrestricted progression_mangoldt⟩

theorem finite_gap {h : ℕ} (pos : 0<h) :
    missing (level h)≤floorRisk h ∧ floorRisk h≤ missing (level h)+omitted (h*h.sqrt) :=
  ThetaPairwiseCapturedConductors.sandwich pos progression_mangoldt

end Arxiv.«2501.03234».ThetaPairwiseThetaSource
#print axioms Arxiv.«2501.03234».ThetaPairwiseThetaSource.original
#print axioms Arxiv.«2501.03234».ThetaPairwiseThetaSource.sharp
#print axioms Arxiv.«2501.03234».ThetaPairwiseThetaSource.compare
#print axioms Arxiv.«2501.03234».ThetaPairwiseThetaSource.finite_gap
```

### ThetaThreePrimeGapSource

```lean
import ThetaThreePrimeInteractionGap
import ThetaPNTCorollaries

/-! The irreducible discrepancy between the best pairwise and full-period theta fits over ordinary primes. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaThreePrimeGapSource
open ThetaNaturalPrimeMeans (primeMean)
open ThetaPairwiseFourierLoss (floorRisk)
open ThetaPairwiseResidueTables (level)
open ThetaDisjointPrimeCofactors (missing)
open ThetaConductorModelMean (coefficient)
open ThetaPairwiseOptimalFits (fitted)
open ThetaPNTCorollaries (progression_mangoldt)

theorem limits (H : ℕ) : Tendsto (fitted H) atTop (𝓝 (floorRisk H)) :=
  ThetaPairwiseOptimalFits.fitted_limit H progression_mangoldt

theorem lower : ∃ c : ℝ,0<c ∧ ∀ᶠ H : ℕ in atTop,
    c<((H.sqrt:ℝ)*log H.sqrt)^3*(floorRisk H-missing (level H)) :=
  ThetaThreePrimeInteractionGap.lower progression_mangoldt

theorem upper {C : ℝ} (hc : coefficient<C) : ∀ᶠ H : ℕ in atTop,
    ((H*H.sqrt:ℕ):ℝ)*(floorRisk H-missing (level H))<C :=
  ThetaThreePrimeInteractionGap.upper progression_mangoldt hc

end Arxiv.«2501.03234».ThetaThreePrimeGapSource
#print axioms Arxiv.«2501.03234».ThetaThreePrimeGapSource.limits
#print axioms Arxiv.«2501.03234».ThetaThreePrimeGapSource.lower
#print axioms Arxiv.«2501.03234».ThetaThreePrimeGapSource.upper
```
