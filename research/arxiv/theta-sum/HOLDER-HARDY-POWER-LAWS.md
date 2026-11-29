# Hölder continuity for every signed Hardy power of degree at least two

For \(d\ge1\), let \(M_p(d)=\sum_{h\ \mathrm{even}}x_h|x_h|^d\), where \(x_h=S'(h,p)/p\). Its limiting law \(\nu_d\) for equally weighted prime denominators satisfies the uniform bound
\[
 \nu_d([t-r,t+r]) \le 2(4\cdot 3^{1+d}r)^{1/(3(1+d))}\qquad(t\in\mathbb R,\ r\ge0).
\]
In particular the signed quadratic moment \(d=1\) has a \(1/6\)-Hölder continuous distribution function. In each fixed reduced class modulo \(q\) the CDF satisfies the same increment estimate with an additional factor \(\varphi(q)\). The relative prime frequency exists for every measurable set with countable boundary. This excludes **every** \(d\ge1\) from the possible exceptions in the countability theorem. [High-degree bounds](ThetaHardyHolderLaws.lean) · [Countable exceptions](ATOMLESS-HARDY-POWER-DEGREES.md) · [Original prime laws](SIGNED-POWER-PRIME-LAWS.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 257 modules, including the 239 notebook sources, the pinned DeepMind source, fifteen external PNT modules and both documented bridges. All 800 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## A prime flip with uniform displacement

Write \(s=1+d\ge2\). Multiplication of a profinite unit \(x\) by the coordinate flip at an odd prime \(\ell\) preserves Haar probability and reverses its \(\ell\)-primary component. The term with label \((1,\ell)\) changes by exactly \(2\ell^{-s}\) in absolute value. Every changing term has second coordinate divisible by \(\ell\). Removing that factor gives an injective reindexing by coprime odd labels. Away from \((1,1)\) their total weight is at most \(9/16\), since the sum of inverse squares over all positive odd integers is at most \(5/4\) and \((5/4)^2-1=9/16\). Thus, pointwise for the profinite mark \(F_d\),
\[
 \tfrac78\ell^{-s}\le |F_d(\mathrm{flip}_\ell x)-F_d(x)|\le\tfrac{25}{8}\ell^{-s}.
\]
[Flip support and leading term](ThetaHardyFlipTerms.lean) · [Remaining mass](ThetaHardyFlipMass.lean) · [Displacement](ThetaHardyFlipSeparation.lean)

Take \(p_0=3\) and choose a prime \(4p_n<p_{n+1}\le8p_n\) by Bertrand's postulate. Set \(r_n=p_n^{-s}/4\). The event \(|F_d-t|\le r_{n+1}\) and its translate by the \(p_{n+1}\)-flip are disjoint. Both lie in \(|F_d-t|\le r_n\). The lower displacement gives disjointness, and the upper displacement and \(4^s\ge16\) give containment. Haar invariance halves the probability at each step. Since \(p_n\le3\cdot8^n\), the corresponding mass at radius \(3^{-s}8^{-ns}/4\) is at most \(2^{-n}\). Interpolation gives the exponent above. Conditioning on a reduced progression increases any event probability by at most \(\varphi(q)\). [Disjoint translates](ThetaHardyFlipConcentration.lean) · [Geometric scales](ThetaHardyGeometricMass.lean) · [Interpolation and atomlessness](ThetaHardyHolderMass.lean)

## Source comparison

The summands use \(S'\) from the pinned DeepMind statement. At \(d=0\) their sum is the normalized original \(S(p)/p\). Matt Gaiser’s hosted OMA proof of Conjecture 4.4 gives eventual pointwise lower growth for the linear sum, and Fraser’s revised preprint gives its leading asymptotic. The concentration estimate here concerns \(d\ge1\). For \(0<d<1\) the preceding result gives at most countably many possibly atomic degrees. Liu and Zhang analyze even powers of individual Hardy sums at fixed denominator. Lägeler proves distribution results for individual sums modulo an integer. The checked DeepMind, OMA, personal and Left to Solve records yielded no matching concentration bound for these signed prime aggregates. [DeepMind source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [Liu and Zhang](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10379/1658ojm.pdf) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Gaiser’s OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser’s revised preprint](https://zenodo.org/records/23935368)

The following declarations discharge the fixed-progression prime number theorem using the independently replayed Wiener source. Codex assisted with the derivation and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyHolderLaws
import ThetaHardyDegreeFrequencies
import ThetaPNTCorollaries

/-! Explicit Hölder continuity of the limiting prime distributions at every degree at least one. -/
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Set
namespace Arxiv.«2501.03234».ThetaHardyHolderLawPNT
open ThetaHardyFlipConcentration ThetaHardyGeometricMass ThetaHardyHolderMass ThetaHardyHolderLaws
open ThetaPrimeLaw ThetaHardyPowerPrimeLaw ThetaHardyAtomlessDegrees ThetaShortConditionalLaw
open ThetaHardyDegreeFrequencies ThetaDyadicLaw ThetaSignedHardyPower

theorem original {d : ℝ} (hd : 1≤d) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) ∧
      NullSingletonClass (ν : Measure ℝ) ∧ ∀ t r : ℝ, 0≤r →
        (ν : Measure ℝ).real (Metric.closedBall t r) ≤ 2*(r/radius d 0)^exponent d := by
  have h : 0<d := by linarith
  exact ⟨haarLaw (markL1 h),ThetaHardyPowerPrimeLaw.weak ThetaPNTCorollaries.progression_mangoldt h,
    atomless h (outside hd),fun t _ hr => global hd t hr⟩

theorem classes {d : ℝ} (hd : 1≤d) {q a : ℕ} (hq : 0<q) (ha : a<q) (hu : a.Coprime q) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (progressionLaw q a (fun p => moment p d)) atTop (𝓝 ν) ∧
      (∀ E : Set ℝ, MeasurableSet E → (frontier E).Countable →
        Tendsto (frequency q a d E) atTop (𝓝 ((ν : Measure ℝ).real E))) ∧
      ∀ s t : ℝ, s≤t → cdf (ν : Measure ℝ) t-cdf (ν : Measure ℝ) s ≤ q.totient*(2*((t-s)/radius d 0)^exponent d) := by
  have h : 0<d := by linarith
  have ap : ThetaNaturalPrimeMeans.ProgressionMangoldt := ThetaPNTCorollaries.progression_mangoldt
  exact ⟨law (markL1 h) (positive ap hq ha hu),ordinary ap hq ha hu (ThetaHardyPowerPrimeLaw.represents h),
    fun _ m b => ThetaHardyDegreeFrequencies.original ap hq ha hu h (outside hd) m b,
    fun _ _ hst => class_cdf ap hq ha hu hd hst⟩

#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardyHolderLawPNT
```
