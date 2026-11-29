# Prime conductors in the limiting theta variance

Let \(R(p)=S(p)/p-\tfrac12\log p\) for the [pinned integer theta sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean). Write \(A(q)=\sum_{\mathrm{cond}(\chi)=q}|C_\chi|^2\) for the contribution at exact conductor \(q\) in the [Parseval formula for its limiting variance](ThetaSpectralVariance.lean). Here \(p\) is the prime at which the theta sum is evaluated and \(q\) is the conductor of a coefficient in its variance.

There is a single real constant \(K\ge 1/32768\) such that
\[
\lim_{\substack{q\to\infty\\q\ \mathrm{prime}}}q^2 A(q)=K,\qquad
\lim_{Y\to\infty}Y\log Y
\sum_{\substack{q\ge Y\ \mathrm{prime}\\q\equiv a\bmod m}} A(q)
=\frac{K}{\varphi(m)}
\]
for every fixed \(m\ge1\) and \(0\le a<m\) coprime to \(m\). In particular, the entire prime-conductor tail is asymptotic to \(K/(Y\log Y)\). The [tail over all conductors](https://github.com/vincentkoc/solved-conjectures/pull/238) has order \(1/Y\). [Individual odd conductors](INDIVIDUAL-CONDUCTOR-ENERGY.md) satisfy two-sided inverse-square bounds. The limit along prime conductors gives a common leading coefficient and a distribution of their tail among fixed residue classes. The value of \(K\), the distribution among composite conductors and pointwise positivity of \(S(p)\) remain separate questions.

## Kernel replay

Independent Lean 4.33.1 replay checked 130 modules, including the 112 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 488 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The character average

At an odd prime conductor \(q\), every odd character is primitive. Write \(E(\chi)=\sum_{n\ge1}\mathrm{weight}_\chi(n)\) for the absolutely convergent correction in the [coefficient formula](ThetaConductorDecay.lean), and put
\[
 B(\chi)=(2-\chi(2))^2 E(\chi)L(1,\chi)^2.
\]
Then \(q^2 A(q)\) equals \(q/(2\pi^2\varphi(q))\) times the mean of \(|B(\chi)|^2\) over the odd characters. The norm of the phase at two is accounted for in this identity. [Exact transfer](ThetaPrimeConductorLimit.lean)

Take \(P_N(\chi)=\sum_{1\le n<N}\chi(n)/n\). For \(2N^2<q\), the mean square of \(P_N^2\) equals its integer product diagonal. Only pairs \(ab=cd\) survive the odd-character average. The diagonal increases to a finite limit. The mean-square approximation to \(L(1,\chi)^2\) at a growing cutoff then gives approximations by fixed \(P_M^2\) with arbitrarily small limiting mean-square error. The summable bound \(4^{16}n^{-3/2}\) for the Euler correction is uniform in the character. Together these facts approximate \(B\) by a fixed polynomial in finitely many \(\chi(n)\) and their conjugates. Its mean square is exactly constant for all sufficiently large prime conductors by the same orthogonality argument applied to cross-products. The normalized Euclidean norm gives convergence for \(B\). [Fixed approximation](ThetaPrimeAmplitudeApproximation.lean) · [Polynomial mean squares](ThetaConductorPolynomials.lean)

## The prime tail

With \(w(n)=1/[n(n+1)]\), summation by parts transfers the Cesàro mean of any nonnegative sequence \(b(n)\) to the limit of \(Y\sum_{n\ge Y} b(n)w(n)\). For the prime logarithmic weights in a fixed progression, the prime number theorem supplies the mean \(1/\varphi(m)\). Splitting at \(AY\) with fixed \(A>1\) removes the logarithmic weight. The remaining error beyond \(AY\) tends to at most \(1/[A\varphi(m)]\) before taking \(A\to\infty\). Finally \(A(q)/w(q)\to K\) through prime conductors, so the same asymptotic transfer gives the displayed limit. [Tail comparison](ThetaWeightedTailComparison.lean) · [Progression theorem](ThetaPrimeConductorProgressions.lean)

[Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234) give the original theta-sum questions. [DeepMind issue 7589](https://github.com/google-deepmind/formal-conjectures/issues/7589) gives a Hardy-row reduction. [Xu and Zhang, Lemma 7](https://www.impan.pl/shop/en/publication/transaction/download/product/82312) give classical asymptotics for twisted products of squared \(L(1,\chi)\) values over odd characters. Our average includes the theta-specific Euler correction and is transferred to the original variance. The literature and registry comparison supports the scope of the notebook result.

## Fixed-progression input

The individual prime-conductor limit is unconditional in the notebook source. The ordinary source file for the progression tails takes the fixed-progression prime number theorem as an argument. The following checked specialization supplies it from [the pinned Wiener proof](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) using the [existing adapter](NATURAL-PRIME-MEAN.md).

```lean
import ThetaPNTCorollaries
import ThetaPrimeConductorProgressions

/-! Prime-conductor variance tails with the fixed-progression prime number theorem supplied. -/
namespace Arxiv.«2501.03234».ThetaPrimeConductorLimitPNT
open Filter Topology Real ThetaAllConductorEnergy ThetaPrimeAmplitudeLimit
open ThetaLogTailWindow ThetaSelectedPrimeReciprocal

theorem original : ∃ K : ℝ, 1/32768 ≤ K ∧
    Tendsto (fun q : ℕ => (q:ℝ)^2*energy q) primes (𝓝 K) ∧
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected (fun _ => True) energy) Y) atTop (𝓝 K) ∧
    ∀ {m a : ℕ}, 1 ≤ m → a.Coprime m → a < m →
      Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected (fun q => q%m=a) energy) Y)
        atTop (𝓝 (K/m.totient)) := by
  obtain ⟨K,hK,H,F⟩ := ThetaPrimeConductorProgressions.original ThetaPNTCorollaries.progression_mangoldt
  refine ⟨K,hK,H,?_,F⟩
  simpa only [Nat.mod_one,eq_self,Nat.totient_one,Nat.cast_one,div_one] using
    F (m:=1) (a:=0) le_rfl (by decide) (by decide)

#print axioms original
end Arxiv.«2501.03234».ThetaPrimeConductorLimitPNT
```
