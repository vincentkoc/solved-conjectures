# Smooth densities of the signed Hardy prime laws

Fix \(d>0\). For each prime \(p\), put \(x_h=S'(h,p)/p\) on the even rows \(1\le h<p\) and let \(M_p(d)=\sum_h x_h|x_h|^d\). With equal weight on each prime, the limiting law of \(M_p(d)\) has a nonnegative, compactly supported \(C^\infty\) density. The same holds in each fixed reduced progression with normalization by its own prime count. The density and its support can depend on the progression. [Prime-law theorems](ThetaHardySmoothPrimeLaws.lean) · [Exact definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Construction of the limiting law](SIGNED-POWER-PRIME-LAWS.md)

For each such law \(\nu\), there are \(C,\eta>0\) and a nonempty open interval \(I\) such that \(\nu(E)\le C|E|\) for every Borel set \(E\), and \(\nu(E)\ge\eta|E|\) whenever \(E\subseteq I\). Here \(|E|\) is Lebesgue measure. For each fixed \(E\) with Lebesgue-null boundary, \(\nu(E)\) is the limit of the relative prime frequency. In particular the lower bound applies to every subinterval of one interval, however short. It gives no finite-sample rate uniform over varying sets. [Measure comparison and original prime frequencies](ThetaHardyPrimeIntervalComparison.lean) · [Interval argument](ThetaHardyDensityIntervals.lean)

## Fourier estimate

For the global law and each fixed reduced progression, the characteristic function satisfies
\[
 |\widehat\nu(t)|\le \exp\!\left(-c_d\,\frac{t^{1/(1+d)}}{\log t}\right)
\]
for all sufficiently large positive \(t\). The same \(c_d>0\) works in every fixed progression. The starting frequency may depend on the progression. Conjugation gives the negative-frequency estimate. [Common decay constant](ThetaHardyPrimeLawDecay.lean) · [Invariance of the restricted Haar measure](ThetaHardyClassOrbit.lean) · [Frequency normalization](ThetaHardyLawFourierSamples.lean)

Write \(F_d\) for the continuous profinite-unit representative, and \(s=1+d\). Choose all \(m\) primes in a frequency interval \(P<p\le8P\) with \(P\asymp_d t^{1/s}\). Each prime \(p\) has a conditional one-coordinate characteristic function bounded in modulus by some \(0<\rho_d<1\), uniformly in the other coordinates. Chebyshev's bounds give \(m\gg_d t^{1/s}/\log t\) and \(m/t\to0\). [One-coordinate contraction](ThetaHardyPrimeDamping.lean) · [Prime interval](ThetaHardyFrequencyPrimeCount.lean) · [Lower bound](ThetaHardyFrequencyPrimeLower.lean)

A row indexed by \((u,b)\) sees only the selected primes dividing \(b\). Write its joint displacement as the sum of its singleton displacements plus an error \(E_{u,b}\). With \(k\) selected prime divisors, the error vanishes for \(k<2\); otherwise its magnitude is at most \(2(k+1)(ub)^{-s}\). Factor its nonlinear phase as \(1+U_{u,b}\), with \(|U_{u,b}|\le t|E_{u,b}|\). In the finite product expansion an interaction touching \(k\) prime coordinates costs at most \(\rho_d^{-k}\), since the integration over each untouched coordinate retains its full contraction. This pays only for the coordinates of terms actually selected in that expansion. [Row supports and errors](ThetaHardyRowInteractions.lean) · [Finite product estimate](ThetaHardyInteractionProduct.lean)

For any prescribed subset \(D\) of the prime interval, summing \((ub)^{-s}\) over denominators divisible by every prime in \(D\) costs at most \(\prod_{p\in D}p^{-s}\) times the total absolute row weight. Since \(p^{-s}\le1/t\), summing the priced errors over all supports of size at least two costs \(O_d(m^2/t)\) in the exponent. The total bound is \(\rho_d^m\exp(O_d(m^2/t))\). Absolute convergence recovers the full Hardy mark. Haar translation transfers the estimate to its characteristic function. High prime-coordinate translations preserve every fixed residue condition. [Divisor budget](ThetaHardyDivisorMass.lean) · [Summation over supports](ThetaHardyInteractionMass.lean) · [Full expansion](ThetaHardyExpandedOrbit.lean) · [Invariant-law estimate](ThetaHardyStretchedDecay.lean)

Every polynomially weighted Fourier moment is therefore integrable. The square-integrable density construction supplies absolute continuity. Fourier inversion tested against compactly supported smooth functions identifies the smooth inverse transform with the Radon–Nikodym density almost everywhere. Positivity and the compact support bound then hold for the continuous representative. [Weighted moments](ThetaHardyRapidFourierMoments.lean) · [Almost-everywhere inversion](ThetaHardyDensityInversion.lean) · [Smooth density](ThetaHardySmoothDensity.lean) · [Square-integrable construction](SQUARE-INTEGRABLE-HARDY-PRIME-LAWS.md)

## Sources and scope

Liu and Zhang study even moments of individual Hardy sums, and Lägeler studies individual Hardy-sum distributions. Here one observation is the full signed row aggregate at one prime denominator. The estimate assumes \(d>0\), precisely where the absolute row majorant converges. Matt Gaiser’s hosted OMA proof of Conjecture 4.4 and Fraser’s revised asymptotic concern the linear endpoint \(d=0\). Neither is used as an input to the smooth-density proof. [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Lägeler](https://arxiv.org/abs/2207.04828) · [Original preprint](https://arxiv.org/abs/2501.03234) · [Gaiser’s OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser’s revised preprint](https://zenodo.org/records/23935368) · [Upstream issue](https://github.com/google-deepmind/formal-conjectures/issues/7589)

The notebook's fixed-progression prime number theorem is discharged by the pinned Wiener bridge below. Codex assisted with the derivation and formalization. [Prime number theorem bridge](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaHardyPrimeIntervalComparison
import ThetaPNTCorollaries

/-! Smooth densities and two-sided local concentration for the actual prime samples. -/
noncomputable section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
namespace Arxiv.«2501.03234».ThetaHardySmoothLawPNT
open ThetaHardySmoothPrimeLaws ThetaHardyDegreeFrequencies ThetaSignedHardyPower ThetaPrimeLaw ThetaDyadicLaw

theorem original {d : ℝ} (hd : 0<d) : ∃ ν : ProbabilityMeasure ℝ,SmoothDensity ν.toMeasure ∧
    Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) :=
  ThetaHardySmoothPrimeLaws.original ThetaPNTCorollaries.progression_mangoldt hd

theorem classes {d : ℝ} (hd : 0<d) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    ∃ (ν : ProbabilityMeasure ℝ) (C η u v : ℝ),SmoothDensity ν.toMeasure ∧
      Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) ∧
      0<C ∧ 0<η ∧ u<v ∧ ∀ E : Set ℝ,MeasurableSet E →
        ν.toMeasure E≤ENNReal.ofReal C*volume E ∧ (E⊆Ioo u v → ENNReal.ofReal η*volume E≤ν.toMeasure E) ∧
        (volume (frontier E)=0 → Tendsto (frequency q r d E) atTop (𝓝 (ν.toMeasure.real E))) :=
  ThetaHardyPrimeIntervalComparison.classes ThetaPNTCorollaries.progression_mangoldt hd hq hr hu

#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardySmoothLawPNT
```
