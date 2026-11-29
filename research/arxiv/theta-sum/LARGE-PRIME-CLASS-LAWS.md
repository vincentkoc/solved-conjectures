# Residual laws in every class of a large prime modulus

Write \(R(p)=S(p)/p-\tfrac12\log p\) for the original signed sum. For every \(\varepsilon>0\), every sufficiently large **prime modulus** \(q\) has the following property. At every sufficiently large \(X\), simultaneously for all reduced \(r\bmod q\) and real \(t\),
\[
\left|
\frac{\#\{p\le X:p\ {\rm prime},\ p\equiv r\bmod q,\ R(p)\le t\}}{\#\{p\le X:p\ {\rm prime},\ p\equiv r\bmod q\}}
-\frac{\#\{p\le X:p\ {\rm prime},\ R(p)\le t\}}{\pi(X)}
\right|<\varepsilon .
\]
The starting sample endpoint may depend on \(q,\varepsilon\); it is common to all the residues and thresholds. [Original count theorem](ThetaPrimeClassThresholds.lean) · [Canonical integer sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 367 modules, including the 349 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 1036 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Quantitative law comparison

Let \(\nu\) be the global limiting law and \(\nu_{q,r}\) the limiting law in the reduced class \(r\). Let \(A(d)\) be the global variance at exact primitive conductor \(d\) and \(\Lambda(q)=\sum_{n\ge1}A(nq)\). Earlier evaluations give \(q^2A(q)\to K\) and \(q^2\Lambda(q)\to D\) through prime moduli, with \(2.729<K<2.734\) and \(3.145<D<3.165\). [Prime layer](PRIME-CONDUCTOR-EULER-PRODUCT.md) · [Divisible-conductor mass](OPTIMAL-PERIOD-CONSTANT.md)

For **every** reduced class and **every** real 1-Lipschitz test \(f\), including unbounded tests,
\[
 \left|\int f\,d\nu_{q,r}-\int f\,d\nu\right|
 \le \sqrt{\varphi(q)\Lambda(q)}
 \sim \sqrt{D/q}.
\]
In the Lévy–Prokhorov metric the class distance is bounded by
\[
 d_{\rm LP}(\nu_{q,r},\nu)
 \le (\varphi(q)\Lambda(q))^{1/3}+\Lambda(q)^{1/3}
 \sim (D/q)^{1/3}.
\]
The asymptotic equivalents refer to the displayed upper bounds. [Test inequality](ThetaPrimeClassTransport.lean) · [Metric estimate](ThetaPrimeClassLawDistance.lean) · [Rate calculation](ThetaPrimeClassDistanceScale.lean)

For a *single* 1-Lipschitz test, let \(V_q(f)\) be the mean square across all \(\varphi(q)\) reduced classes of the displayed difference of integrals. For odd prime \(q\),
\[
 V_q({\rm id})=A(q)\ \le\ \sup_{{\rm Lip}(f)\le1}V_q(f)\ \le\ \Lambda(q).
\]
Thus the optimal across-class variance has order \(q^{-2}\). Given any \(\varepsilon>0\), its multiple by \(q^2\) lies strictly between \(K-\varepsilon\) and \(D+\varepsilon\) for all sufficiently large primes \(q\). The lower estimate is attained by testing the class means against the identity function. [Identity test](ThetaLinearClassVariance.lean) · [Supremum and endpoint bounds](ThetaMaximalClassVariance.lean)

## Common predictors

A periodic predictor of period \(m\) coprime to \(q\) has precisely its unconditional law on every reduced \(q\)-class, by the Chinese remainder theorem. Its expected squared error under Haar measure can be made as small as the mass omitted by period \(m\). Letting \(m\) run through the \(q\)-free parts of factorials brings this bound down to \(\Lambda(q)\). The composition of a 1-Lipschitz test with that predictor has the same conditional mean on every fibre. Subtract this common mean, use the quadratic inequality on each fibre, then average. Centering by the global test mean only improves the bound. For the identity test, conditional means are the prior Fourier predictor, whose squared unit mean is exactly \(A(q)\). [Coprime independence](ThetaPrimeClassPredictors.lean) · [Fibre contraction](ThetaClassTestVariance.lean) · [Nonlinear variance](ThetaNonlinearClassVariance.lean)

For the metric bound, both laws use the same distribution of the coprime predictor. The mean squared error in one fibre is at most \(\varphi(q)\) times the global error. Two real observables on a common probability space with mean squared difference at most \(s^3\) have Lévy–Prokhorov distance at most \(s\). Apply this on each space and use the triangle inequality through the common law. The global CDF is continuous, hence uniformly continuous; convergence in this metric then controls every threshold. For fixed \(q\), ordinary convergence of the finitely many empirical class laws permits one sample endpoint for all classes. [Quadratic comparison](ThetaQuadraticLawDistance.lean) · [Common law](ThetaClassProxyLaw.lean) · [Continuous CDF comparison](ThetaUniformClassCDF.lean) · [Atomlessness](ATOMLESS-PRIME-RESIDUAL-LAW.md)

## Scope and reproduction

The sampling parameter is the prime denominator of the signed aggregate. The comparison varies an additional prime modulus. The canonical pointwise sign and eventual growth conjectures remain open here. The ordinary proof assumes the fixed-progression PNT; the following specialization supplies it from the pinned Wiener proof. [Source paper](https://arxiv.org/abs/2501.03234) · [Individual Hardy sums](https://arxiv.org/abs/2207.04828) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaPNTCorollaries
import ThetaLargePrimeClassLaws

/-! Large-prime-modulus law comparison for the original theta residual, using the fixed-progression PNT. -/
namespace Arxiv.«2501.03234».ThetaLargePrimeClassLawsPNT
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaPrimeAmplitudeLimit
open ThetaPrimeConductorProduct ThetaPrimeDivisibleMass ThetaMaximalClassVariance ThetaLargePrimeClassLaws

theorem original :
    ∃ F : G →₁[haar] ℝ,Represents (fun p : ℕ => (S p:ℝ)/p-Real.log p/2) F ∧
      estimates ThetaPNTCorollaries.progression_mangoldt F ∧
      (∀ ε : ℝ,0 < ε → ∀ᶠ q : ℕ in primes,
        constant-ε < (q:ℝ)^2*best ThetaPNTCorollaries.progression_mangoldt F q ∧
        (q:ℝ)^2*best ThetaPNTCorollaries.progression_mangoldt F q < constantSum+ε) ∧
      (∀ ε : ℝ,0 < ε → ∀ᶠ q : ℕ in primes,∀ᶠ X : ℕ in atTop,∀ r : ℕ,r<q → r.Coprime q → ∀ t : ℝ,
        |ThetaAtomlessClassLaws.frequency q r (Iic t) X-ThetaAtomlessResidualLaw.frequency (Iic t) X| < ε) :=
  ThetaLargePrimeClassLaws.original ThetaPNTCorollaries.progression_mangoldt

#print axioms original
end Arxiv.«2501.03234».ThetaLargePrimeClassLawsPNT
```
