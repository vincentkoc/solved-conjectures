# The prime-conductor theta variance constant

Write \(A(q)=\sum_{\operatorname{cond}\chi=q}|C_\chi|^2\) for the exact-conductor contribution to the limiting variance of \(S(p)/p-\frac12\log p\) over primes \(p\). Define
\[
 H_t=\frac{1+3/t^2+1/t^4}{(1-1/t^2)^3}
       +\frac{t^2}{(t-1)^2(t^2-1)^2},\qquad
 K=\frac8{\pi^2}\prod_{\substack{t\ \mathrm{prime}\\t>2}} H_t .
\]
Then \(q^2A(q)\to K\) through prime conductors. More precisely, **\(2.729<K<2.734\)**. For each fixed reduced class \(a\bmod m\), the variance contributed by prime conductors \(q\ge Y\) in that class is asymptotic to \(K/(\varphi(m)Y\log Y)\). The integer \(S\) is the double floor-parity sum in the pinned source. These statements concern the variance over evaluation primes \(p\). Positivity of \(S(p)\) at every odd prime remains open. [Pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Variance coefficients](ThetaSpectralVariance.lean) · [Existence of the prime-conductor limit](PRIME-CONDUCTOR-LIMIT.md) · [Product formula](ThetaPrimeConductorProduct.lean) · [Numerical enclosure](ThetaPrimeProductNumerical.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 147 modules, including the 129 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 534 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Local factors

The squared conductor coefficient uses the amplitude
\((2-\chi(2))^2 L(1,\chi)^2\sum_n w_\chi(n)\) for primitive odd characters. For any fixed finite prime set and all sufficiently large prime conductors, the character second moment of a finite polynomial factors over the distinct primes. Unique factorization separates the labels in the character-orthogonality calculation. An arbitrary finite harmonic sum whose support contains a sufficiently long initial interval approximates \(L(1,\chi)^2\) after squaring, in the normalized character mean. Applying this to products of finite geometric sums gives an approximation by finite Euler products. The correction factors converge uniformly even as the character and its conductor vary. Together with the fourth-moment bound this permits the finite prime sets to grow. [Prime phase independence](ThetaPrimeTensorEnergy.lean) · [Harmonic support estimate](ThetaSparseSquareApproximation.lean) · [Truncated Euler products](ThetaSmoothEulerApproximation.lean) · [Uniform correction](ThetaUniformCorrectionProduct.lean) · [Mean-square transfer](ThetaFullAmplitudeCutoff.lean)

At \(t=2\), the numerator cancels the reciprocal Euler factor and leaves amplitude \(4\). For odd \(t\) put \(d=(t-1)(t^2-1)\). With \(|z|=1\), the local amplitude is
\[
 \frac{1+(t+1-tz^{-1}-z)/d}{(1-z/t)^2}.
\]
Its Laurent coefficients are \(-t/d\) at frequency \(-1\) and \((n+1+1/(t^2-1))/t^n\) at \(n\ge0\). They are absolutely summable and their squared sum is \(H_t\). Multiplication by \(z\) preserves the modulus and converts the expansion into ordinary polynomials for the character mean. The factor \(16\) from the prime two and the normalization \(1/(2\pi^2)\) in the exact variance formula give \(8/\pi^2\). [Cancellation at two](ThetaProductCutoff.lean) · [Fourier coefficients](ThetaLocalConductorFactor.lean) · [Absolute convergence](ThetaShiftedEulerSeries.lean) · [Finite product moments](ThetaRationalProductMean.lean)

## Certified tail and computation

For every odd prime \(t\), \(1\le H_t\le1+12/t^2\). If a finite set contains all odd primes up to \(Y>12\) and \(P\) is \(8/\pi^2\) times its product, then \(P\le K\le P\,Y/(Y-12)\). This follows from \(\sum_{n>Y}n^{-2}\le1/Y\) and \(\exp(x)\le(1-x)^{-1}\) for \(0\le x<1\). [Product convergence](ThetaConductorFactorProduct.lean) · [Truncation error](ThetaProductEnclosure.lean)

At \(Y=8192\), outward rounding with scale \(10^8\) bounds the unscaled partial product between \(336751327/10^8\) and \(336752355/10^8\). Lean proves the rounding inequalities for every cutoff and checks the integer computation in the kernel. For \(90<n<91^2\) the certificate uses \(\gcd(n,90!)=1\), which detects compositeness throughout that interval by the least-prime-factor bound. The numerical theorem combines the resulting inequalities with the rational bounds \(3.1415<\pi<3.1416\). [Certificate recurrence](ThetaConductorProductCertificate.lean) · [Integer certificate and interval](ThetaPrimeProductNumerical.lean)

## Sources and scope

The motivating paper states conjectures about \(S(p)\). Its existing DeepMind issue records Hardy-sum reductions. Xu and Zhang prove related fourth-moment formulas for character sums and twisted products of squared \(L(1,\chi)\)-values. Here the local Euler correction is the one in the prime variance of the original theta sum. The source comparison establishes the scope of the Lean theorem and makes no historical priority claim. [Paper](https://arxiv.org/abs/2501.03234) · [Existing DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Xu and Zhang, Lemma 7](https://www.impan.pl/shop/en/publication/transaction/download/product/82312)

The numerical module imports the full notebook proof. For the progression statement the separate bridge below supplies the fixed-progression prime number theorem from the pinned Wiener source. Both conductor limits use the same explicit \(K\). [PNT adapter](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaPNTCorollaries
import ThetaPrimeProductNumerical

/-! Euler-product evaluation of the prime-conductor asymptotics, with the fixed-progression PNT supplied. -/
namespace Arxiv.«2501.03234».ThetaPrimeProductEvaluationPNT
open Filter Topology Real ThetaPrimeConductorProduct ThetaPrimeAmplitudeLimit ThetaAllConductorEnergy
open ThetaLogTailWindow ThetaSelectedPrimeReciprocal

theorem original :
    2729/1000 < constant ∧ constant < 2734/1000 ∧
    Tendsto (fun q : ℕ => (q:ℝ)^2*energy q) primes (𝓝 constant) ∧
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected (fun _ => True) energy) Y) atTop (𝓝 constant) ∧
    ∀ {m a : ℕ},1 ≤ m → a.Coprime m → a < m →
      Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected (fun q => q%m=a) energy) Y)
        atTop (𝓝 (constant/m.totient)) := by
  have H := @ThetaPrimeConductorProduct.progression ThetaPNTCorollaries.progression_mangoldt
  refine ⟨ThetaPrimeProductNumerical.original.1,ThetaPrimeProductNumerical.original.2,
    ThetaPrimeConductorProduct.original,?_,H⟩
  simpa only [Nat.mod_one,eq_self,Nat.totient_one,Nat.cast_one,div_one] using
    H (m:=1) (a:=0) le_rfl (by decide) (by decide)

#print axioms original
end Arxiv.«2501.03234».ThetaPrimeProductEvaluationPNT
```
