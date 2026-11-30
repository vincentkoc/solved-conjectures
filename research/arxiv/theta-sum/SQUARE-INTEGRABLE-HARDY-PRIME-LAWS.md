# Square-integrable densities for the signed Hardy prime laws

Fix \(d>0\). For each prime \(p\), sum \(x_h|x_h|^d\) over the even rows \(1\le h<p\), where \(x_h=S'(h,p)/p\) in the pinned source. The resulting numbers \(M_p(d)\), averaged with equal weight over primes, have a limiting probability measure with a square-integrable Lebesgue density. The same conclusion holds in every fixed reduced progression, with each sample normalized by the prime count in that progression. For every Borel set whose boundary has Lebesgue measure zero, its relative prime frequency exists and equals its limiting probability. The boundary may be uncountable. [Prime statements](ThetaHardyLebesguePrimeLaws.lean) · [Global density](ThetaHardySquareDensity.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Characteristic function decay

Let \(F_d\) denote the continuous mark on the profinite units whose Haar pushforward is the limiting law. The proof gives
\[
 \left|\mathbb E\exp(itF_d)\right|
 \le C_d(1+\log t)^2/t
\]
for all sufficiently large positive \(t\). Conjugation gives the corresponding negative-frequency bound. For every \(c>0\) the values at \(cn,\ n\in\mathbb Z\), have summable squared moduli. [Frequency estimate](ThetaHardyFourierDecay.lean) · [Identification with the limiting measure](ThetaHardyLawFourierSamples.lean) · [Earlier prime law](SIGNED-POWER-PRIME-LAWS.md)

Write \(s=1+d\). A change at the prime coordinate \(p\) only affects terms whose second index is divisible by \(p\). A mixed difference at two distinct primes \(p,q\) only sees multiples of \(pq\); absolute convergence bounds it uniformly by \(2B_d(pq)^{-s}\). For \(m\) independent translations with all \(p^{-s}\le z\), the mark increment differs from the sum of single-coordinate increments by at most \(B_d m^2 z^2\). [Two-prime estimate](ThetaHardyMixedPrimeDifferences.lean) · [Joint translations](ThetaHardyPrimeLinearization.lean)

At frequencies \(t\asymp_d p^s\), a single prime coordinate has conditional characteristic function of modulus at most \(\rho_d<1\), uniformly in the starting point. This follows from the earlier parity covariance and the inequality \(\cos u\le 1-2u^2/\pi^2\) for \(|u|\le\pi\). Select \(m=\lceil K_d\log t\rceil\) distinct primes in a fixed-ratio window at scale \(t^{1/s}\). Chebyshev’s elementary bounds supply enough primes. The product of the single-coordinate factors costs at most \(1/t\); the nonlinear remainder costs at most \(O_d(m^2/t)\). Integration preserves the original Haar characteristic function. [Single-coordinate damping](ThetaHardyPrimeDamping.lean) · [Prime supply](ThetaHardyDampingPrimeSupply.lean) · [Finite product estimate](ThetaHardyOrbitProduct.lean) · [Haar integration](ThetaHardyHaarFrequency.lean)

Periodizing on a circle longer than the compact range of \(F_d\) yields square-summable Fourier coefficients. The circle Fourier basis identifies an \(L^2\) vector representing integration against the wrapped law. Unwrapping gives a Lebesgue density on the real line. A fixed class law is dominated by \(\varphi(q)\) times the global law; truncating the corresponding Radon–Nikodym derivative transfers square integrability. [Circle Fourier criterion](ThetaHardyCirclePlancherel.lean) · [Interval lift](ThetaHardyUnwrapDensity.lean) · [Domination](ThetaHardyDominatedDensities.lean)

## Primary sources and scope

The statistic takes the signed aggregate of all canonical even Hardy rows at each prime. Liu and Zhang study even-power means of individual Hardy sums, and Lägeler studies distributions of individual sums. Earlier notebook results give Hölder bounds for the CDF of the signed aggregate. The square-integrable density excludes a singular component. The argument uses \(d>0\) for absolute convergence of the mark series. At the linear endpoint, Matt Gaiser’s OMA submission addresses the pinned lower growth of \(S(p)\), and Fraser’s revised preprint gives its leading asymptotic. The density of the linear residual law is a separate question. Codex assisted with the derivation and formalization. [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · [Lägeler](https://arxiv.org/abs/2207.04828) · [Earlier Hölder theorem](ALL-DEGREE-HARDY-LAWS.md) · [Original paper](https://arxiv.org/pdf/2501.03234v3) · [Gaiser’s OMA submission](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser’s preprint](https://zenodo.org/records/23935368) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589)

The following declarations discharge the prime-distribution input using the pinned Wiener bridge. The analytic statements about Haar measure and the characteristic-function decay use elementary prime supply. [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay](../../README.md)

```lean
import ThetaHardyLebesguePrimeLaws
import ThetaPNTCorollaries

/-! Original-prime square-integrable densities with the progression prime number theorem discharged. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Arxiv.«2501.03234».ThetaHardyLebesgueLawPNT
open ThetaPrimeLaw ThetaHardyDegreeFrequencies ThetaDyadicLaw ThetaSignedHardyPower

theorem classes {d : ℝ} (hd : 0<d) {q r : ℕ}
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    ∃ (ν : ProbabilityMeasure ℝ) (k : ℝ → ℝ), MemLp k 2 volume ∧
      ν.toMeasure=volume.withDensity (fun x => ENNReal.ofReal (k x)) ∧
      Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) ∧
      ∀ E : Set ℝ,MeasurableSet E → volume (frontier E)=0 →
        Tendsto (frequency q r d E) atTop (𝓝 (ν.toMeasure.real E)) :=
  ThetaHardyLebesguePrimeLaws.classes ThetaPNTCorollaries.progression_mangoldt hd hq hr hu

theorem original {d : ℝ} (hd : 0<d) :
    ∃ (ν : ProbabilityMeasure ℝ) (k : ℝ → ℝ), MemLp k 2 volume ∧
      ν.toMeasure=volume.withDensity (fun x => ENNReal.ofReal (k x)) ∧
      Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) :=
  ThetaHardyLebesguePrimeLaws.original ThetaPNTCorollaries.progression_mangoldt hd

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyLebesgueLawPNT
```
