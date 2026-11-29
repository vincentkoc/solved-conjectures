# Leading constant of the full theta variance tail

Let \(V\) be the limiting prime sample variance of \(S(p)/p-\tfrac12\log p\). Let \(V_{\le Y}\) include the squared Fourier coefficients of all primitive characters of conductor at most \(Y\). Then
\[
 \lim_{Y\to\infty}Y(V-V_{\le Y})=C,\qquad 1.085<C<1.089 .
\]
The earlier sharp-order theorem gives \(c\le Y(V-V_{\le Y})\le 449280\). This result supplies the limit, its Euler product, and a kernel-certified numerical enclosure. The cutoff includes conductor \(Y\). [Previous two-sided result](https://github.com/vincentkoc/solved-conjectures/pull/238) · [Pinned \(S\)](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Paper](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 178 modules, including the 160 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 620 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The local mean

Use \(K=\frac8{\pi^2}\prod_{t>2} H_t\) and \(g_t=(1-t^{-2})^{-2}/H_t\) from the [individual conductor formula](CONDUCTOR-SHARP-EXTREMA.md), where all products here range over odd primes and
\[
 H_t=\frac{1+3t^{-2}+t^{-4}}{(1-t^{-2})^3}+\frac{t^2}{(t-1)^2(t^2-1)^2}.
\]
The tail coefficient is
\[
 C=\frac K2\prod_{t>2}\left(1-\frac1t+g_t\left(\frac1t-\frac1{t^2(t-1)}\right)\right).
\]
Conductor parity accounts for the factor \(1/2\). At \(t\), absence of divisibility gives weight \(1\), valuation one gives \(g_t(1-(t-1)^{-2})\), and higher valuation gives \(g_t\). Their natural densities are \(1-1/t,\ 1/t-1/t^2,\ 1/t^2\). A finite expansion in the indicators of \(t\mid q\) and \(t^2\mid q\) proves independence in the ordinary conductor mean. The truncation after \(t\le T\) costs at most \(16K/T\) uniformly in the conductor. For the product of the means the additive error is at most \(16/T^2\); the certificate uses exact rational arithmetic through \(T=256\). [Prime-conductor limit](https://github.com/vincentkoc/solved-conjectures/pull/565) · [Enclosure for \(K\)](PRIME-CONDUCTOR-EULER-PRODUCT.md)

## Passage to the original variance

Write \(A(q)\) for the exact-conductor mass. The model gives the ordinary mean \(C\) of \(q^2 A(q)\). The same mean holds with \(q(q+1)\) in place of \(q^2\), since \(qA(q)\to0\). Discrete summation by parts with \(1/[q(q+1)]=1/q-1/(q+1)\) yields \(Y\sum_{q\ge Y}A(q)\to C\). Grouping the full Parseval sum by conductors identifies the tail after the inclusive cutoff. The ordinary modules prove the coefficient and the tail, and the bridge below supplies the fixed-progression prime number theorem in the statement about the original prime sample variance. The pointwise sign of \(S(p)\) remains open. [Parseval](https://github.com/vincentkoc/solved-conjectures/pull/228) · [Fixed-progression bridge](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Upstream sign reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

```lean
import ThetaPNTCorollaries
import ThetaFullConductorTailConstant
import ThetaConductorTailCertificate

/-! The coefficient of the original sample-variance cutoff, with the fixed-progression PNT supplied. -/
namespace Arxiv.«2501.03234».ThetaFullConductorTailPNT
open Finset Filter Topology Real ThetaSpectralVariance ThetaFullVarianceTail ThetaConductorModelMean
open ThetaCharacterPrimeMeans

theorem original : 1085/1000<coefficient ∧ coefficient<1089/1000 ∧
    ∃ V : ℝ,Tendsto (sampleVariance (fun p => (S p:ℝ)/p-log p/2)) atTop (𝓝 V) ∧
      Tendsto (fun Y : ℕ => (Y:ℝ)*(V-∑ u∈through Y,u.mass)) atTop (𝓝 coefficient) :=
  ⟨ThetaConductorTailCertificate.original.1,ThetaConductorTailCertificate.original.2,
    ThetaFullConductorTailConstant.original ThetaPNTCorollaries.progression_mangoldt⟩
#print axioms original
end Arxiv.«2501.03234».ThetaFullConductorTailPNT
```
