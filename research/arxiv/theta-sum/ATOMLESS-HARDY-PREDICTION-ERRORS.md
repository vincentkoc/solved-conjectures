# Atomless errors for same-prime Hardy predictions

## Kernel replay

Lean 4.33.1 checked 34 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 403 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 419 notebook sources and 1191 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Fix a finite list of positive degrees \(d_1,\dots,d_k\) and a Lipschitz function \(J:\mathbb R^k\to\mathbb R\). At each prime, form the signed Hardy moments \(M_p(d)=\sum_h y_h|y_h|^d\) from the normalized even interior rows \(y_h=S'(h,p)/p\). In every fixed reduced residue class the errors
\[
 E_J(p)=\frac{S(p)}p-\frac12\log p-J\big(M_p(d_1),\ldots,M_p(d_k)\big)
\]
have a limiting law with a continuous, strictly increasing CDF. For every Borel set of countable boundary, the proportion computed using the class's own prime count converges to its limiting mass. In particular the frequency of any one exact error is zero, and every nonempty open interval has positive frequency. The case modulo one gives the ordinary prime law. [Finite predictions](ThetaFiniteHardyPredictionLaw.lean) · [Pinned canonical sums](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Paper](https://doi.org/10.1007/s00025-025-02584-2)

## Why a predictor cannot create an atom

Let \(F\) be the residual's Haar representative. Write \(\tau_\ell\) for the involution reversing only the \(\ell\)-adic unit coordinate. For every measurable \(g\) with
\[
 \ell\sup_x|g(\tau_\ell x)-g(x)|\longrightarrow0
 \qquad(\ell\to\infty\text{ through primes}),
\]
the set \(\{x:F(x)-g(x)=a\}\) has Haar mass zero for every real \(a\). Borel event indicators admit bounded factorial-cylinder approximants in Haar \(L^1\). Thus changing a high prime coordinate moves a vanishing fraction of any fixed event. On the part of an equality event that stays inside it, \(\Delta_\ell F=\Delta_\ell g\). The bounded Gauss witness times \(\ell\Delta_\ell F\) consequently has vanishing integral over the event, using uniform square integrability on the fraction that moves. Centered fixed cylinders have zero prime-average correlation, while one witness has uniformly positive mean. Together these facts force at least one witness to detect any positive-mass event. [Graph exclusion](ThetaPrimeResidualGraphExclusion.lean) · [Event test](ThetaPrimeFlipGraphTest.lean) · [Positive-mass witness](ThetaPositiveEventWitness.lean)

For each \(d>0\), only rows whose denominator is divisible by \(\ell\) contribute to the flip of \(M_x(d)\). Absolute summation gives a uniform \(O_d(\ell^{-1-d})\) displacement. Finite vectors and Lipschitz composition preserve the required \(o(\ell^{-1})\) estimate. Subtracting a continuous predictor preserves full support on every fixed class by the joint Haar graph theorem. The frequency statement samples the predictor and residual at the same prime. [Displacement bound](ThetaSubcriticalHardyFlips.lean) · [Joint support](JOINT-HARDY-RESIDUAL-SUPPORT.md)

## The mean square reconstruction error

Take the earlier predictor \(\tfrac12\log p+D+M_p(d)-A(d)\), where \(D\) is the residual mean and \(A(d)=\sum_{n\ge1,\ n\ \mathrm{odd}}n^{-(1+d)}\). For every fixed \(d>0\), its mean square error on a fixed reduced class \(r\bmod q\) has a limit \(v\) satisfying
\[
 0<v\le\varphi(q)\,C d^2
\]
with the same absolute \(C\) for all degrees and classes. The strict lower inequality follows because errors in \((1,2]\) have positive limiting frequency. The upper inequality allows the limiting risk to tend to zero with the degree. Fraser proves a prime asymptotic, and Gaiser's accepted OMA proof covers the pinned eventual-growth statement. The present theorem concerns the centered same-prime prediction error. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) [Canonical discrepancy](ThetaCanonicalHardyErrorLaw.lean) · [Mean square reconstruction](MELLIN-RECONSTRUCTION.md)

Liu and Zhang study even power means for Hardy sums. Lägeler treats individual Hardy-sum residue distributions. The graph exclusion above concerns the centered double sum and a finite prediction from actual signed row moments. [Liu–Zhang](https://doi.org/10.18910/10379) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The source modules name the fixed-progression prime number theorem as a hypothesis. The ordinary-prime specialization below supplies the pinned Wiener proof. Codex assisted with the proof and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaCanonicalHardyErrorLaw
import ThetaPNTCorollaries

/-! Atomless errors and positive mean square risk for the ordinary prime samples. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPredictionErrorsPNT
open ThetaSmoothPredictionErrors ThetaFiniteHardyPredictionLaw ThetaCanonicalHardyErrorLaw ThetaDyadicLaw

theorem finite {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {k : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) {J : (Fin k → ℝ) → ℝ} {L : NNReal} (hJ : LipschitzWith L J) :
    ∃ ν : ProbabilityMeasure ℝ,classLaw q r (fun p => (S p:ℝ)/p-Real.log p/2-J (samples D p)) ν :=
  ThetaFiniteHardyPredictionLaw.original ThetaPNTCorollaries.progression_mangoldt hq hr hu hD hJ

theorem canonical {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) : ∃ ν : ProbabilityMeasure ℝ,classLaw q r (discrepancy d) ν :=
  ThetaCanonicalHardyErrorLaw.original ThetaPNTCorollaries.progression_mangoldt hq hr hu hd

theorem risk : ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d →
    ∀ {q r : ℕ},0<q → r<q → r.Coprime q → ∃ v : ℝ,0<v ∧ v≤q.totient*(C*d^2) ∧
      Tendsto (progressionMean q r (fun p => discrepancy d p^2)) atTop (𝓝 v) :=
  ThetaCanonicalHardyErrorLaw.risk ThetaPNTCorollaries.progression_mangoldt

#print axioms finite
#print axioms canonical
#print axioms risk
end Arxiv.«2501.03234».ThetaHardyPredictionErrorsPNT
```
