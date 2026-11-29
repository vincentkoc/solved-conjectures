# Diffuse mass in the limiting prime theta residual law

For primes \(p\), let \(R(p)=S(p)/p-\tfrac12\log p\), with the integer sum \(S\) from the pinned DeepMind statement. Let \(\nu\) denote the weak limit of the equally weighted empirical laws of \(R(p)\) for \(p\le X\). The atomic part of \(\nu\) has mass less than **13.78%**. In fact every countable \(E\subset\mathbb R\) satisfies
\[
  \nu(\mathbb R\setminus E)\ \ge\ K/D\ >\ 0.8622.
\]
There exists a submeasure \(\mu\le\nu\) of mass at least \(K/D\) that gives zero mass to every singleton. Here \(K=\lim_{\ell\to\infty}\ell^2 A(\ell)\) and \(D=\lim_{\ell\to\infty}\ell^2\sum_{n\ge1} A(n\ell)\), through primes \(\ell\), with \(A(q)\) the variance at exact primitive conductor \(q\). [Canonical definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Prime-conductor constant](PRIME-CONDUCTOR-EULER-PRODUCT.md) · [Prime-divisible constant](OPTIMAL-PERIOD-CONSTANT.md) · [Lean declarations](ThetaDiffusePrimeResidualLaw.lean)

The qualifier “weak limit” matters. The empirical law at any finite \(X\) is supported on finitely many points. Earlier results establish full support for the limiting law, which is also possible for purely atomic measures. The remaining atomic mass, absolute continuity of the diffuse part, and the sign of \(S(p)\) at each individual prime are open here. [Full support](https://github.com/vincentkoc/solved-conjectures/pull/380) · [Original paper](https://arxiv.org/abs/2501.03234) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Kernel replay

Independent Lean 4.33.1 replay checked 333 modules, including the 315 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 956 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## A single prime coordinate

Write \(F\) for the Haar representative of \(R\) on the profinite unit group. For each odd prime \(\ell\), let \(t_\ell\) negate the \(\ell\)-adic coordinate and fix all others. The Chinese remainder theorem gives compatible units at every factorial level. Haar invariance gives \(F(x)\) and \(F(t_\ell x)\) the same law. For \(W_\ell=\ell(F(x)-F(t_\ell x))\), one has
\[
 \int W_\ell^2\le 4\ell^2\sum_{n\ge1} A(n\ell).
\]
Indeed, \(t_\ell\) fixes every periodic predictor of period coprime to \(\ell\). Transfer its mean squared error from primes to Haar measure using lower semicontinuity, then exhaust the prime-to-\(\ell\) conductors by the prime-to-\(\ell\) parts of factorials. Consequently the unscaled difference tends to zero in probability. On any fixed finite set of residual values \(E\), the mass of points with \(F(x)\in E\) and \(F(t_\ell x)\ne F(x)\) tends to zero. This follows by bounding departure from each individual atom with punctured neighborhoods and the common marginal law. [Displacement bound](ThetaHaarPrimeDisplacement.lean) · [Coupling](ThetaPrimeCoordinateCoupling.lean) · [Departures](ThetaMarkedCovariance.lean)

## The mass inequality

At prime conductor, replace the complex character amplitude by a fixed polynomial to within a prescribed mean-square error. Keep the true Gauss phase in its Fourier coefficients \(b_\chi\). The odd inverse Gauss transform is a sine on the unit residues. A monomial translates this test, so the rescaled real part \(Z_\ell\) of the polynomial's Fourier series has a bound uniform in \(\ell\) for that polynomial. The prime mean identifies the signed Haar pairing with the genuine coefficients of \(F\). With \(B_\ell=\ell^2\sum_\chi |b_\chi|^2\), the two estimates are
\[
   \int W_\ell Z_\ell\ge\ell^2 A(\ell)+B_\ell-\varepsilon,
   \qquad \int Z_\ell^2\le B_\ell.
\]
The lower estimate is the polarization identity and the polynomial approximation error. [Gauss phase](ThetaGaussAmplitudePhase.lean) · [Uniform bound](ThetaPrimeFourierWitness.lean) · [Pairing](ThetaHaarPrimeWitness.lean) · [Stability](ThetaScaledLayerStability.lean)

Put \(a=\nu(\mathbb R\setminus E)\) for finite \(E\). The indicator of \(F\notin E\) can be approximated in Haar \(L^1\) by fixed factorial-period functions, using clipped distances to \(E\). Each approximant is independent of \(Z_\ell^2\) for all sufficiently large primes by the Chinese remainder theorem. Therefore \(\int_{\{F\notin E\}}Z_\ell^2=a\int Z_\ell^2+o(1)\). On \(\{F\in E\}\) the signed pairing contributes \(o(1)\), by the departure estimate, boundedness of \(Z_\ell\), and the uniform bound on \(\int W_\ell^2\). [Indicator approximation](ThetaHaarAtomMarkers.lean) · [Independence](ThetaCoprimeHaarTests.lean) · [Weighted limit](ThetaHaarEscapingPrimeMixing.lean)

For \(b>a\), apply \(W_\ell Z_\ell\le b W_\ell^2/4+Z_\ell^2/b\) off \(E\). This gives \(\int W_\ell Z_\ell\le bD+B_\ell+o(1)\) in upper limit after subtracting \(B_\ell\). The polynomial energy cancels between the two estimates. Sending the approximation error to zero and \(b\downarrow a\) gives \(K\le aD\). Increasing finite subsets exhaust any countable set. Restricting \(\nu\) to the complement of its countable set of atoms gives the asserted diffuse submeasure. [Fixed-prime inequality](ThetaDiffuseMassInequality.lean) · [Limit](ThetaQuantitativeDiffuseMass.lean) · [Diffuse submeasure](ThetaDiffuseSubmeasure.lean)

## Comparison and formal scope

The upstream file defines \(S(k)=\sum_{1\le h<k} S'(h,k)\) and states pointwise positivity for every odd prime. This result concerns the distribution of that same \(S\) after division by \(p\) and logarithmic centering. The conjugate-character transforms act on rows of the arithmetic sum. Distributions of individual Hardy sums over numerators have a different sample space. The ordinary theorem takes the fixed-progression prime number theorem as a hypothesis. The wrapper below supplies the independently replayed Wiener proof, giving the displayed conclusion without an analytic hypothesis. [Individual Hardy sums modulo an integer](https://arxiv.org/abs/2207.04828) · [Earlier limiting law](PRIME-RESIDUAL-LAW.md) · [Fixed-progression bridge](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaPNTCorollaries
import ThetaDiffusePrimeResidualLaw

/-! Quantitative diffuse mass in the limiting law of the signed prime theta residual, using the fixed-progression PNT. -/
namespace Arxiv.«2501.03234».ThetaDiffuseResidualPNT
open Filter Topology Set MeasureTheory ThetaPrimeLaw ThetaDiffusePrimeResidualLaw

theorem original : 8622/10000 < fraction ∧ ∃ ν : ProbabilityMeasure ℝ,
    Tendsto (empirical (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
    (∀ s : Set ℝ,s.Countable → fraction ≤ (ν : Measure ℝ).real sᶜ) ∧
    ∃ μ : Measure ℝ,μ ≤ (ν : Measure ℝ) ∧ NullSingletonClass μ ∧ fraction ≤ μ.real univ :=
  ⟨numerical,ThetaDiffusePrimeResidualLaw.original ThetaPNTCorollaries.progression_mangoldt⟩

#print axioms original
end Arxiv.«2501.03234».ThetaDiffuseResidualPNT
```
