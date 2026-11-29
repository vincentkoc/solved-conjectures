# Isolated coincidences of signed Hardy profiles

For an odd prime \(p\), put \(x_h=S'(h,p)/p\) for even \(1\le h<p\), and let \(M_p(d)=\sum_h x_h|x_h|^d\). Two independently sampled profinite units almost surely give profiles whose coincidence degrees have no accumulation point in the positive real axis. This statement treats all degrees of the same pair simultaneously. Its prime-distribution consequence gives a **single countable set** \(D\subset(0,\infty)\) such that, whenever \(d>0\) and \(d\notin D\), the limiting distribution of \(M_p(d)\) has no atoms. This holds simultaneously along every fixed reduced arithmetic progression. In each class, the relative frequency of \(M_p(d)\in E\) converges for every measurable \(E\) with countable boundary, including intervals with arbitrary real endpoints. This analytic argument permits an empty exceptional set. [Signed prime laws](SIGNED-POWER-PRIME-LAWS.md) · [Class frequencies](ThetaHardyDegreeFrequencies.lean)

There is a quantitative distinction between large and small atoms. On any compact \(K\subset(0,\infty)\), and for any \(\eta>0\), at most finitely many degrees have a global atom of mass at least \(\eta\). Indeed, the square of its mass is at most the probability \(C(d)\) that two independent marks agree. For every \(d_0>0\), \(C(d)\to0\) as \(d\to d_0\) through \(d\ne d_0\). [Collision probabilities](ThetaHardyCollisionDegrees.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 250 modules, including the 232 notebook sources, the pinned DeepMind source, fifteen external PNT modules and both documented bridges. All 784 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## How prime coefficients separate the profiles

For a profinite unit \(x\), the Hardy mark \(F_d(x)\) is the value at \(s=1+d\) of an absolutely convergent Dirichlet series. Group the ordered coprime odd labels \((u,b)\) by their product \(n=ub\). For an odd prime \(\ell\) the only two labels are \((\ell,1)\) and \((1,\ell)\). The coefficient is \(1+\sigma_\ell(x)\), where the sign records the parity of the least positive representative of \(x^{-1}\bmod\ell\). Each sign is balanced. Signs at different primes are orthogonal by the Chinese remainder theorem. [Analytic series and coefficient recovery](ThetaHardyDirichletProfile.lean) · [Prime coefficients](ThetaHardyPrimeBits.lean)

Fix one unit \(y\). The sum of \(\sigma_\ell(x)\sigma_\ell(y)\) over the first \(N\) odd primes has second moment exactly \(N\). Wherever the first \(N\) signs all agree it equals \(N\), so the probability of matching every prime sign is zero. Fubini then gives distinct coefficient profiles for almost every independent pair \(x,y\). If its coincidence degrees accumulated inside \((0,\infty)\), analytic uniqueness on the right half-plane and uniqueness of Dirichlet coefficients would force all its prime coefficients to agree. Dominated convergence for the coincidence indicators proves the punctured limit for \(C\). Each positive level set of \(C\) is locally finite inside \((0,\infty)\), which yields the countable exception. [Second moment and product measure](ThetaHardyProfileSeparation.lean) · [Isolated coincidences](ThetaHardyProfileZeros.lean) · [Haar laws and their restrictions](ThetaHardyAtomlessDegrees.lean)

## Sources and scope

The pinned DeepMind file supplies the row \(S'\) and the aggregate \(S\). At \(d=0\) the signed moment is \(S(p)/p\), whose centered residual has its own prime distribution. Here \(d>0\) is fixed before taking the prime limit. The result concerns equally weighted prime denominators. Lägeler investigates individual Hardy sums, and Liu and Zhang treat even moments at a fixed denominator. The checked DeepMind, OMA and Left to Solve records yielded no matching atomlessness theorem for this family. Matt Gaiser’s hosted OMA proof of Conjecture 4.4 gives eventual pointwise lower growth at the linear endpoint. Fraser’s revised preprint gives its leading asymptotic. The profile-coincidence statement treats positive degrees. [Gaiser’s OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser’s revised preprint](https://zenodo.org/records/23935368). [Canonical source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [Lägeler](https://arxiv.org/abs/2207.04828) · [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The following corollary discharges the fixed-progression prime number theorem using the pinned Wiener source. Codex assisted with the derivation and formalization. [Prime number theorem bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyDegreeFrequencies
import ThetaPNTCorollaries

/-! Atomless signed Hardy moment distributions for all but countably many positive degrees.
Every fixed reduced progression has prime frequencies for sets with countable boundary. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyDegreeLawPNT
open ThetaHardyDegreeFrequencies ThetaHardyAtomlessDegrees ThetaHardyPowerPrimeLaw
open ThetaShortConditionalLaw ThetaPrimeLaw ThetaSignedHardyPower ThetaDyadicLaw

theorem original : ∃ D : Set ℝ, D.Countable ∧ ∀ d : ℝ, ∀ hd : 0<d, d∉D →
    Tendsto (empirical (fun p => moment p d)) atTop (𝓝 (haarLaw (markL1 hd))) ∧
    NullSingletonClass (haarLaw (markL1 hd) : Measure ℝ) ∧
    ∀ q r : ℕ, 0<q → r<q → r.Coprime q →
      ∃ ν : ProbabilityMeasure ℝ, Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) ∧
        NullSingletonClass (ν : Measure ℝ) ∧ ∀ E : Set ℝ, MeasurableSet E → (frontier E).Countable →
          Tendsto (frequency q r d E) atTop (𝓝 ((ν : Measure ℝ).real E)) := by
  refine ⟨exceptional,ThetaHardyAtomlessDegrees.countable,?_⟩
  intro d hd he
  have ap : ThetaNaturalPrimeMeans.ProgressionMangoldt := ThetaPNTCorollaries.progression_mangoldt
  refine ⟨ThetaHardyPowerPrimeLaw.weak ap hd,atomless hd he,?_⟩
  intro q r hq hr hu
  exact ⟨law (markL1 hd) (positive ap hq hr hu),
    ordinary ap hq hr hu (ThetaHardyPowerPrimeLaw.represents hd),
    restricted hd he _,fun _ m b => ThetaHardyDegreeFrequencies.original ap hq hr hu hd he m b⟩

#print axioms original
end Arxiv.«2501.03234».ThetaHardyDegreeLawPNT
```
