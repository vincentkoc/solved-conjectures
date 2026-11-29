# Hölder continuity for the signed Hardy prime laws at every positive excess degree

Let \(d>0\), \(x_h=S'(h,p)/p\), and \(M_p(d)=\sum_{h\ {\rm even},\,1\le h<p}x_h|x_h|^d\). Its limiting distribution \(\nu_d\) over equally weighted primes satisfies
\[
  \nu_d([t-r,t+r])\le C(d)\,r^{\gamma(d)}\qquad(t\in\mathbb R,\ r\ge0)
\]
for some \(C(d)>0\) and \(\gamma(d)>0\). One pair of constants works in every fixed reduced class modulo \(q\) after multiplying \(C(d)\) by \(\varphi(q)\). The class CDF has the same Hölder increment bound. The relative prime frequency exists for every measurable set with countable boundary. The countable exceptional set allowed by the analytic collision argument is empty. For \(d\ge1\) the direct flip argument gives the sharper explicit exponent \(1/[3(1+d)]\). [All-degree bounds](ThetaHardyAllDegreeLaws.lean) · [Empty exceptional set](ThetaHardyAllDegreeHolder.lean) · [Analytic collision argument](ATOMLESS-HARDY-POWER-DEGREES.md) · [Explicit high-degree bound](HOLDER-HARDY-POWER-LAWS.md)

## Kernel replay

Lean 4.33.1 checked 35 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 239 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 256 notebook sources and 832 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

## Conditional parity correlation

Write \(s=1+d\). The limiting mark \(F_d(x)\) is the absolutely convergent sum of \((ub)^{-s}\sigma_{u,b}(x)\) over coprime positive odd \(u,b\). Fix a large odd prime \(p\). For each unit \(v\bmod p\) choose a profinite translation \(\rho_v\) that induces multiplication by \(v\) modulo \(p\) and fixes every modulus coprime to \(p\). Let \(E_v\) be the uniform finite average and take the mean-zero witness \(\sigma_{1,p}(\rho_v x)\). All terms with \(p\nmid b\) drop out. For \(b=pc\), \(p\nmid c\), and fixed coprime odd \(u,c\),
\[
 \left|E_v\big[\sigma_{u,pc}(\rho_v x)\sigma_{1,p}(\rho_v x)\big]-\frac1{uc}\right|
 \le\frac{u(2c+1)+2}{p-1}.
\]
The bound holds for every \(x\). In the CRT representative \(0\le n<pc\) one has \(n\equiv ut\bmod p\) and \(n\equiv a\bmod c\) for a fixed \(a\). On each band \(m=\lfloor ut/p\rfloor\), the quotient \(\lfloor n/p\rfloor\) runs through a full system of residues modulo \(c\) in every block of length \(c\). Since \(c\) is odd, the alternating signs over a full block sum to one. The incomplete blocks cost at most \(2c\) per band and each band length is within one of \(p/u\). The signed average of the \(u\) bands has a surviving positive term since \(u\) is odd. [CRT and raw error](ThetaHardyCRTParityTest.lean) · [Prime-coordinate translations](ThetaHardyPrimeTranslations.lean) · [Unit average](ThetaHardyPrimeOrbitMean.lean)

All normalized terms are dominated by \((uc)^{-s}\). Termwise convergence gives, uniformly in \(x\),
\[
 p^s E_v\big[F_d(\rho_v x)\sigma_{1,p}(\rho_v x)\big]
 \ \longrightarrow\ \sum_{\substack{u,c\ {\rm odd}\\(u,c)=1}}(uc)^{-(s+1)}\ \ge 1 .
\]
The terms with higher powers of \(p\) in the second coordinate are included in that domination. [Exact series](ThetaHardyCoordinateCovariance.lean) · [Uniform positive limit](ThetaHardyUniformCorrelation.lean)

## From covariance to interval probabilities

Every translation above moves \(F_d(x)\) by at most \(B p^{-s}\), where \(B=2+2\sum_{u,c\ge1}(uc)^{-s}\). For all sufficiently large \(p\), the conditional covariance exceeds \(p^{-s}/2\). If an orbit hits \([t-r,t+r]\), subtract \(t\) inside the covariance. The contributing product is at most \(r\) on the hit event and at most \(r+2Bp^{-s}\) elsewhere. Thus for \(r\le p^{-s}/4\) at least \(1/(8B)\) of the translations miss the interval. If the orbit hits it, the base point lies in the interval widened by \(Bp^{-s}\). Haar invariance then bounds the small interval probability by \(a=1-1/(8B)\) times the widened probability. [Uniform motion bound](ThetaHardyOrbitDisplacement.lean) · [Orbit escape](ThetaHardyOrbitEscape.lean) · [Integrated inequality](ThetaHardyMeasureContraction.lean)

Set \(K=\lceil4B+2\rceil\). Starting at a prime beyond the covariance threshold, choose successive primes between \(Kp\) and \(2Kp\). For some \(R>0\) the probability at radius \(R\tau^n\) is at most \(a^n\), uniformly in the center, where \(\tau=(2K)^{-s}\). Interpolating gives the displayed bound with \(\gamma(d)=\log(a)/\log(\tau)>0\). [Lacunary iteration](ThetaHardyLacunaryConcentration.lean) · [Interpolation](ThetaHardyAllDegreeHolder.lean)

## Source comparison

The summands use the normalized canonical rows \(S'(h,p)/p\). At \(d=0\) their sum is \(S(p)/p\). Matt Gaiser’s hosted OMA proof gives the eventual lower growth of the linear sum in Conjecture 4.4, and Fraser’s revised preprint gives its leading asymptotic. The concentration theorem here fixes \(d>0\). Liu and Zhang study even powers at fixed denominator and Lägeler studies congruences of individual Hardy sums. The checked DeepMind, OMA, Left to Solve and personal records yielded no matching all-degree concentration result for these signed prime aggregates. [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [Liu and Zhang](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10379/1658ojm.pdf) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Gaiser’s proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser](https://zenodo.org/records/23935368) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The following declarations discharge the fixed-progression prime number theorem from the pinned Wiener source. Codex assisted with the derivation and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyAllDegreeLaws
import ThetaPNTCorollaries

/-! Concentration and interval frequencies for the original finite signed Hardy moments. -/
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Set
namespace Arxiv.«2501.03234».ThetaHardyAllDegreeLawPNT
open ThetaPrimeLaw ThetaHardyPowerPrimeLaw ThetaHardyAllDegreeHolder
open ThetaHardyDegreeFrequencies ThetaDyadicLaw ThetaSignedHardyPower

theorem original {d : ℝ} (hd : 0 < d) :
    ∃ (ν : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
      Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) ∧ NullSingletonClass (ν : Measure ℝ) ∧
      ∀ t r : ℝ, 0 ≤ r → (ν : Measure ℝ).real (Metric.closedBall t r) ≤ C * r ^ exponent d :=
  ThetaHardyAllDegreeLaws.original ThetaPNTCorollaries.progression_mangoldt hd

theorem classes {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ}, 0 < q → a < q → a.Coprime q →
      ∃ ν : ProbabilityMeasure ℝ, Tendsto (progressionLaw q a (fun p => moment p d)) atTop (𝓝 ν) ∧
        (∀ E : Set ℝ, MeasurableSet E → (frontier E).Countable →
          Tendsto (frequency q a d E) atTop (𝓝 ((ν : Measure ℝ).real E))) ∧
        ∀ s t : ℝ, s ≤ t → cdf (ν : Measure ℝ) t - cdf (ν : Measure ℝ) s
          ≤ q.totient * (C * (t-s) ^ exponent d) :=
  ThetaHardyAllDegreeLaws.classes ThetaPNTCorollaries.progression_mangoldt hd

#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardyAllDegreeLawPNT
```
