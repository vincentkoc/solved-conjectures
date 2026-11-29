# Sharp variance asymptotics at individual theta conductors

Let \(A(q)\) be the sum of squared primitive Fourier coefficients of conductor \(q\) in the limiting prime variance of the canonical residual \(S(p)/p-\tfrac12\log p\). For \(t\) an odd prime put
\[
 B_t=(1-t^{-2})^{-1},\qquad
 H_t=\frac{1+3t^{-2}+t^{-4}}{(1-t^{-2})^3}
       +\frac{t^2}{(t-1)^2(t^2-1)^2},\qquad
 g_t=B_t^2/H_t,\qquad f_t=1-(t-1)^{-2}.
\]
With \(K=(8/\pi^2)\prod_{t>2}H_t\), every odd conductor satisfies
\[
 q^2 A(q) =
 K\prod_{t\mid q}g_t\prod_{t\parallel q} f_t+o(1)
 \qquad(q\to\infty).
\]
The products are over primes. The error tends to zero uniformly over odd integers, including conductors with arbitrarily many prime factors. At even conductors the variance is exactly zero. [Canonical definition of \(S\)](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Source paper](https://arxiv.org/abs/2501.03234) · [Prime-conductor evaluation](PRIME-CONDUCTOR-EULER-PRODUCT.md)

## Sharp constants

The limsup of \(q^2A(q)\) is \(K\), attained as a limit through primes. The liminf through odd conductors is
\[
 J=\frac8{\pi^2}\prod_{t>2}B_t^2 f_t,\qquad 0<J<K.
\]
Products of distinct odd primes approaching the full odd primorial attain \(J\). For every fixed odd prime \(r\), the limit through \(r^n\) is \(Kg_r\). In particular \(3^{2n}A(3^n)\to 24K/37\). These results determine the sharp asymptotic constants in the earlier two-sided order bounds. [All-conductor order bounds](https://github.com/vincentkoc/solved-conjectures/pull/557) · [Prime-conductor limit](https://github.com/vincentkoc/solved-conjectures/pull/565)

## Kernel replay

Independent Lean 4.33.1 replay checked 164 modules, including the 146 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 581 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Character calculation

Write \(G(q)\) for the number of primitive odd characters. The short polynomial fourth-moment diagonal survives the average over this family on terms coprime to \(q\). The signed primitive trace bounds all off-diagonal terms of each fixed polynomial by a constant times the divisor count. The latter is \(o(G(q))\) over odd conductors. A sparse harmonic cutoff and the uniform fourth moment then justify finite Euler products in the quadratic mean of \(L(1,\chi)^2\).

For \(t\nmid q\) the resulting independent phase contributes \(H_t\). For \(t\mid q\), every character vanishes at \(t\) and the factor becomes \(B_t^2\). All mixed products are bounded termwise by the convergent unramified product. Separately the exact primitive population contributes \(\prod_{t\parallel q} f_t\), with normalized parity error at most \(q/\varphi(q)^2=o(1)\). This separation accounts for why raising a prime divisor's exponent from one to two changes the answer. The lower envelope follows by taking every prime to exponent one. [Xu–Zhang on a related quarter-interval moment](https://www.impan.pl/shop/en/publication/transaction/download/product/82312) · [Xu on primitive character sums](https://onlinelibrary.wiley.com/doi/10.1155/2013/326597)

## Canonical variance

The ordinary Lean modules prove the asymptotic, the prime-power limits, the extremal products and their attainment. The specialization below identifies the measured quantity with the prime sample variance of the pinned \(S\), supplying the fixed-progression prime number theorem. Pointwise positivity of \(S(p)\) for every odd prime remains open. The linked upstream reduction and the Left to Solve entries concern the original conjectures. [Upstream reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Parseval identity](https://github.com/vincentkoc/solved-conjectures/pull/228) · [Fixed-progression bridge](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaPNTCorollaries
import ThetaConductorExtrema

/-! Original prime sample variance and its sharp conductor envelopes. -/
namespace Arxiv.«2501.03234».ThetaConductorExtremaPNT
open Filter Topology Real ThetaSpectralVariance ThetaCharacterPrimeMeans
open ThetaAllConductorEnergy ThetaConductorLowerEnvelope ThetaPrimeConductorProduct
open ThetaConductorPowerLimits
theorem original :
    Tendsto (sampleVariance (fun p => (S p:ℝ)/p-log p/2)) atTop (𝓝 (∑' u : Mode,u.mass)) ∧
    Tendsto (fun q : ℕ => (q:ℝ)^2*energy q-model q) atTop (𝓝 0) ∧
    0<endpoint ∧ endpoint<constant ∧ liminf (fun q : ℕ => (q:ℝ)^2*energy q) odds=endpoint ∧
      limsup (fun q : ℕ => (q:ℝ)^2*energy q) atTop=constant :=
  ⟨(ThetaSpectralVariance.original_variance ThetaPNTCorollaries.progression_mangoldt).2,
    ThetaConductorPowerLimits.all,ThetaConductorExtrema.original⟩
#print axioms original
end Arxiv.«2501.03234».ThetaConductorExtremaPNT
```
