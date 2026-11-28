# Which character coefficients survive ternary averaging?

Let \(F(p)=S(p)/p-\tfrac12\log p\). For each odd \(n\), average \(F(a)\) over the ordered triples of primes \(a+b+c=n\) within \(n^\theta\) of \(n/3\), giving each triple equal weight. Denote the result by \(B_\theta(n)\). For each primitive Dirichlet character \(\chi\) of conductor \(q>1\), the following prime-target limit exists under the ordinary analytic inputs below:
\[
 \lim_{X\to\infty}\frac{1}{\pi(X)}\sum_{p\le X}\chi(p)B_\theta(p)
 =
 \begin{cases}
  \widehat F(\chi)\displaystyle\prod_{\ell\mid q}\frac{1}{\ell^2-3\ell+3},
     &q\ \text{odd and squarefree},\\
  0,&\text{otherwise}.
 \end{cases}
\]
The product runs over distinct primes. The notebook defines \(\widehat F(\chi)\) with the same character convention, without complex conjugation. It evaluates this coefficient in terms of a Gauss sum, \(L(1,\chi)^2\), and an Euler product. The displayed limit is nonzero exactly for odd characters of odd squarefree conductor. Every prime target receives equal weight. The principal mean is the previously evaluated diagonal constant. [Original integer sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Canonical prime-target theorem](ThetaPrimeSummandSpectrum.lean) · [Original coefficients](ThetaPrimitiveSpectrum.lean) · [Principal mean](ThetaPrimeTargetSummands.lean)

## Exact criterion for approximation

For an arbitrary sequence of positive integers \(m_j\), the following three conditions are equivalent.

1. For each \(\varepsilon>0\) and every sufficiently large \(j\), some \(m_j\)-periodic \(g\) satisfies \(\pi(X)^{-1}\sum_{p\le X}|B_\theta(p)-g(p)|\le\varepsilon\) for every sufficiently large \(X\).
2. For each \(\varepsilon>0\) and every sufficiently large \(j\), some \(m_j\)-periodic \(g\) satisfies \(|B_\theta(n)-g(n)|\le\varepsilon\) for every sufficiently large odd \(n\).
3. For every odd prime \(\ell\), eventually \(\ell\mid m_j\).

For necessity, each odd prime supports a primitive odd character. Its surviving coefficient gives a positive lower bound for the error of *every* model with modulus missing that prime. For sufficiency, a finite residue model for the triple average needs only the odd primes dividing its modulus. Representatives of the odd targets already agree modulo two. In comparison, approximation of the original \(F\) in prime mean requires eventual divisibility by every odd prime **power**. [Criterion and modulus-independent error gap](ThetaTernaryModelPeriods.lean) · [Original residual criterion](ThetaModelPeriods.lean)

The mean absolute discrepancy between \(F(p)\) and \(B_\theta(p)\) eventually exceeds each \(c<2C/3\), where \(C\ge968/(375\pi^2)\) is the original signed coefficient modulo three. Even after adding any function \(h(n)\) uniformly approximable on large odd \(n\) by squarefree-periodic models, the prime-mean absolute error of \(B_\theta+h\) is eventually greater than \(1/32\). The sextic character of conductor nine certifies this lower bound and annihilates every such model. [Error bounds and corrections](ThetaTernaryPredictionError.lean) · [Conductor-nine obstruction](ThetaTernaryConductorLoss.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 199 modules, including the 181 notebook sources, the pinned DeepMind source, and the 15 external prime-number theorem modules and two documented bridges. All 666 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Finite calculation and prime inputs

Modulo a prime \(\ell\), there are \(\ell-2+\mathbf{1}_{a=u}\) choices for the second unit summand when the target is \(u\) and the first unit summand is \(a\). If \(u\) is a unit, dividing by the total and testing by any nonprincipal character gives the factor \(1/(\ell^2-3\ell+3)\) at target \(1\). At arbitrary modulus \(M\), changing the target by a multiple of \(\operatorname{rad}(M)\) can be absorbed into the third unit summand. This preserves every joint test of the first **two** coordinates. Chinese remaindering then factors the normalized character average. Primitivity of the two CRT components is needed to multiply the nonprincipal local factors. These finite ring and character statements are unconditional. [Local weights](ThetaTernaryLocalLaw.lean) · [Joint invariance](ThetaTernarySquarefreeRows.lean) · [Primitive factorization](ThetaTernarySquarefreeSpectrum.lean) · [Periodic transform](ThetaTernaryPeriodicSpectrum.lean)

Unweighted counts of sums of units and prime-power Jacobi sums have classical evaluations. The finite normalization above supplies the multiplier for the marked summand problem. The transfer to primes uses the hypotheses of the preceding ternary profile theorem: the theta kernel at exponent \(e\), \(e/64<\beta<\theta<1\), ordinary prime counts in short progressions, the three-form lower bound, the five-form upper bound, the fixed-modulus normalized ternary asymptotic and the fixed-progression prime number theorem. The source comparison there gives the published prime-pattern range \(\theta>5/8\) with the complete Weil input and the elementary theta range \(\theta>3/4\). These transfers concern the mean of the canonical \(S\) over representations. Pointwise positivity of \(S(p)\) remains open. [Hypotheses, normalizations and primary comparisons](PERSISTENT-TERNARY-BIAS.md) · [Cancela–Jaume–Pastine–Videla](https://arxiv.org/abs/1203.2473) · [Long–Pigno–Pinner](https://arxiv.org/abs/1410.6179) · [Original conjectures](https://arxiv.org/pdf/2501.03234v3#page=4) · [Active DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

Codex assisted with the derivation and its Lean formalization.

## Fixed-progression PNT bridge

This specialization uses the elementary theta kernel and the same four ordinary prime-distribution assumptions as the ternary profile theorem. The prime-target coefficient and period criterion are the two conclusions below.

```lean
import ThetaTernaryPredictionError
import ThetaTernaryModelPeriods
import ThetaPNTCorollaries

/-! The prime summand spectrum and exact period criterion with the elementary kernel and progression PNT. -/
namespace Arxiv.«2501.03234».ThetaSummandSpectrumPNT
open Filter Real ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaTernaryResidualProfile
open ThetaPrimitiveSpectrum ThetaTernaryPeriodicSpectrum ThetaPrimeTargetSummands ThetaDirichletRows
open ThetaPrimeSummandSpectrum ThetaTernaryPeriodicBias ThetaCalibratedCone ThetaFivePrimeMoment ThetaTernaryModelPeriods ThetaPNTCorollaries
open scoped Topology
noncomputable section

theorem spectrum {β θ b C : ℝ} (hβ : 3/4<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b) (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1<q) :
    Tendsto (primeMeanC (fun p => symbol χ p*(summand θ p (fun a => (S a:ℝ)/a-log a/2):ℂ)))
      atTop (𝓝 (limit χ)) ∧ (limit χ≠0 ↔ Squarefree q ∧ Odd q ∧ χ.Odd) :=
  ThetaPrimeSummandSpectrum.original (e:=48) (by decide) le_rfl elementary_kernel
    (by norm_num at *;linarith only [hβ]) hθ htop ord hb hC h₃ h₅ hres progression_mangoldt χ hχ hq

theorem periods {β θ b C : ℝ} (hβ : 3/4<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b) (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ)
    {m : ℕ → ℕ} (hm : ∀ j,0 < m j) :
    (MeanPeriods m (fun n => summand θ n residual) ↔
      ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j) ∧
    (UniformPeriods m (fun n => summand θ n residual) ↔
      ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j) := by
  have H : Models θ := fun _ hη => models (e:=48) (by decide) le_rfl elementary_kernel
    (by norm_num at *;linarith only [hβ]) hθ htop ord hb hC h₃ h₅ hres hη
  exact criterion hm H progression_mangoldt

#print axioms spectrum
#print axioms periods
end
end Arxiv.«2501.03234».ThetaSummandSpectrumPNT
```
