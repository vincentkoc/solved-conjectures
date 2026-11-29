# The prime laws of the signed Hardy powers

Let \(x_h=S'(h,p)/p\), for the even indices \(1\le h<p\) in the canonical prime theta sum. For \(d>0\), set \(M_p(d)=\sum_h x_h|x_h|^d\). For each fixed \(d\), the empirical laws over primes \(p\le X\) converge weakly to a compactly supported probability measure \(\nu_d\). Every reduced class modulo every power of two gives **the same law**, when normalized by its own prime count. The mean in each of these classes and over all primes is exactly
\[
 A(d)=\sum_{\substack{n\ge1\\n\ \mathrm{odd}}} n^{-1-d}.
\]
The law is invariant under \(t\mapsto2A(d)-t\). Its support contains a point at most \(1\) and a point at least \(2A(d)-1\). These are distinct for every \(d>0\), since \(A(d)\ge1+3^{-1-d}\). [Profinite symmetry](ThetaHardyPowerReflection.lean) · [Support points](ThetaHardyPowerIdentity.lean) · [Prime means and weak convergence](ThetaHardyPowerPrimeLaw.lean) · [Progression normalization](ThetaHardyPowerDyadic.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

The exact mean satisfies
\[
 \frac1{2d}\le A(d)\le1+\frac1{2d},\qquad \lim_{d\downarrow0}dA(d)=\frac12.
\]
Thus the coefficient \(1/2\) in the original prime mean of \(S(p)/(p\log p)\) also appears as the residue of this family of prime means. The two limits use different orders of operations. For fixed \(d\), primes are averaged first. The preceding signed-moment theorem gives positive and negative progression extremes of order \(d^{-2}\); the mean grows only as \(d^{-1}\). [Sum–integral comparison and residue](ThetaHardyPowerCenter.lean) · [Signed extremes](SIGNED-HARDY-MOMENT-ZEROS.md) · [Original prime mean](NATURAL-PRIME-MEAN.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 99 modules, including the 81 notebook sources, the pinned DeepMind source, fifteen external PNT modules and both documented bridges. All 412 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## An explicit continuous function on the profinite units

Write \(G=\widehat{\mathbb Z}^{\times}\) and give it Haar probability measure. Each ordered pair of coprime positive odd integers \((u,b)\) contributes a coefficient times \((ub)^{-1-d}\). At \(b=1\) the coefficient is \(+1\). For \(b>1\) it is \(+1\) or \(-1\) according as the least residue of \(u x^{-1}\bmod b\) is odd or even. This series converges uniformly in \(x\in G\) because \(\sum_{u,b\ge1}(ub)^{-1-d}<\infty\). Its sum \(F_d\) is continuous, and \(\nu_d\) is its Haar pushforward. The support is exactly the compact range of \(F_d\). Every open set meeting the range has positive probability. [Continuous series](ThetaHardyPowerFunction.lean) · [Open sets and support](ThetaHardyPowerIdentity.lean)

Sending \(x\) to \(-x\) reverses every coefficient with \(b>1\). The constant terms have sum \(A(d)\), giving \(F_d(x)+F_d(-x)=2A(d)\) pointwise. At \(x=1\), pairing \((u,b)\) with \((b,u)\) gives nonnegative weight. The pairs with \(u=1\) or \(b=1\) yield \(F_d(1)\ge2A(d)-1\). Hence \(F_d(-1)\le1\). All finite truncations have odd periods. The Chinese remainder theorem and prime equidistribution therefore preserve their distributions inside each reduced dyadic class; uniform approximation transfers this to the full sum. [Odd-period prime models](ThetaHardyPowerPeriods.lean) · [Reflection of the law](ThetaHardyPowerLawSymmetry.lean) · [Dyadic transfer](ThetaHardyPowerDyadic.lean)

## Primary sources and scope

Liu and Zhang treat ordinary even-power means of individual Hardy sums at a fixed denominator. Lägeler studies distributions of the individual sums. The variable here is the signed aggregate \(M_p(d)\) at a prime denominator, with each prime weighted equally. Earlier notebook results at the linear endpoint concern \(S(p)/p-\tfrac12\log p\). This family has an explicit continuous representative for every fixed \(d>0\). Matt Gaiser’s OMA submission states the literal pinned Conjecture 4.4 and proves an eventual pointwise lower bound for the linear sum. Its hosted checker passed. This replay checks the signed-power laws independently. Fraser’s revised preprint gives the linear asymptotic \(S(p)=\tfrac12 p\log p+O(p(\log p)^{19/20})\). Neither linear statement determines the limiting distribution of the powered rows for a fixed \(d>0\). The DeepMind, OMA and Left to Solve searches returned no matching signed-power prime law. [Gaiser’s OMA submission](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser’s revised preprint](https://zenodo.org/records/23935368). [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · [Lägeler](https://arxiv.org/abs/2207.04828) · [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Earlier residual law](https://github.com/vincentkoc/solved-conjectures/pull/143) · [Earlier dyadic residual law](https://github.com/vincentkoc/solved-conjectures/pull/149)

The ordinary notebook modules expose the fixed-progression prime number theorem as an input to the equidistribution step. The following declarations discharge that input using the pinned, replayed Wiener theorem. Codex assisted with the derivation and formalization. [Fixed-progression bridge](NATURAL-PRIME-MEAN.md) · [Pinned source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaPNTCorollaries
import ThetaHardyPowerIdentity

/-! The empirical signed Hardy power laws and their means with the fixed-progression PNT discharged. -/
noncomputable section
open Filter Real Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPowerLawPNT
open ThetaSignedHardyPower ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaDyadicLaw
open ThetaHardyPowerPrimeLaw ThetaHardyPowerReflection ThetaHardyPowerDyadic

theorem original {d : ℝ} (hd : 0<d) :
    Tendsto (empirical (fun p => moment p d)) atTop (𝓝 (haarLaw (markL1 hd))) ∧
    Tendsto (primeMean (fun p => moment p d)) atTop (𝓝 (center d)) :=
  ⟨weak ThetaPNTCorollaries.progression_mangoldt hd,prime_mean ThetaPNTCorollaries.progression_mangoldt hd⟩

theorem classes {k r : ℕ} (hr : r.Coprime (2^k)) (hlt : r<2^k) {d : ℝ} (hd : 0<d) :
    Tendsto (progressionLaw (2^k) r (fun p => moment p d)) atTop (𝓝 (haarLaw (markL1 hd))) ∧
    Tendsto (progressionMean (2^k) r (fun p => moment p d)) atTop (𝓝 (center d)) := by
  refine ⟨dyadic_law ThetaPNTCorollaries.progression_mangoldt hr hlt hd,?_⟩
  have h := dyadic_test ThetaPNTCorollaries.progression_mangoldt hr hlt hd (φ:=id) LipschitzWith.id
  have he : (∫ x, markL1 hd x ∂ThetaProfiniteUnits.haar)=∫ x, ThetaHardyPowerFunction.mark d x ∂ThetaProfiniteUnits.haar :=
    integral_congr_ae (markIntegrable hd).coeFn_toL1
  simpa only [id_eq,he,haar_mean hd] using h

#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardyPowerLawPNT
```
