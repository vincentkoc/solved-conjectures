# Mean-square separation of congruent prime theta sums

Put \(R(p)=S(p)/p-\tfrac12\log p\), and write \(B,V\) for its one-prime limiting mean and variance. At a fixed modulus \(q\ge1\), sample each pair of primes
\[
 X<p\le2X,\quad p<r\le p+H,\quad p\equiv r\pmod q
\]
once. For \(X^\theta\le H=H(X)\le X\) eventually, with \(1/6<\theta\le1\), the sample has asymptotic size \(XH/(\varphi(q)\log^2 X)\). The mean squared difference \((R(p)-R(r))^2\) tends to \(2(V-E_q)\). The mean centered product \((R(p)-B)(R(r)-B)\) tends to \(E_q\), where
\[
 E_q=\sum_{\substack{\chi\ {\rm primitive}\\{\rm cond}(\chi)\mid q}}|C_\chi|^2 .
\]
Here \(C_\chi\) is the prime correlation of the centered original residual with \(\chi\). Each primitive character occurs once. [Squared difference and centered product](ThetaCongruentPrimeSpread.lean) · [Finite Parseval identification](ThetaSameClassEnergy.lean) · [Primitive spectrum](SPECTRAL-VARIANCE.md) · [Pinned signed sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

For any sequence of fixed positive levels \(q_j\), the limiting mean squared differences tend to zero as \(j\to\infty\) **if and only if every fixed odd integer eventually divides \(q_j\)**. The order of limits matters. For each \(j\), first let \(X\to\infty\) at \(q=q_j\). The squarefree primorials, for example, miss the second ternary digit. For a modulus budget \(\log q\le6Y\), the smallest limiting mean squared difference has order \(1/(Y\log Y)\). Every such modulus gives the lower bound \(2/(1048576\cdot128^2Y\log Y)\) for all sufficiently large \(Y\). The least common multiple of \(1,\dots,Y\) meets the budget and attains the matching order. [Divisibility criterion](ThetaGapVarianceExhaustion.lean) · [Prime-power witnesses](ThetaGapSpectralDigits.lean) · [One-prime period-budget bounds](PERIOD-BUDGET.md)

**Which gap restrictions change the sign of the centered product?** Exactly the moduli with an odd prime divisor. For a power of two, including \(1\), every gap residue \(d\) with positive prime-pair density has limiting mean product zero. For every other modulus the same-class answer \(E_q\) is positive. At some fixed nonzero pair of opposite gap residues \(d,-d\), the prime-pair density is positive and both limiting mean products are at most \(-E_q/(\varphi(q)-1)\). The residues can coincide when \(d=-d\bmod q\). All means use the actual count of the specified gap class. The bound is attained at modulus three. [Classification and opposite-sign bound](ThetaGapBiasClassification.lean) · [Weighted averaging on the admissible gap classes](ThetaCompatibleGapSigns.lean) · [Exact mod-three signs](NEARBY-PRIME-PAIRS.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 271 modules, including the 253 notebook sources, the pinned DeepMind source, and the 15 external prime-number theorem modules and two documented bridges. All 777 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Proof

Over the units modulo \(q\), let \(u(a)=(\mathbb E[R-B\mid a])/\varphi(q)\), extended by zero to nonunits. Multiplying each class by \(\chi(a)\) and summing identifies its multiplicative Fourier coefficient with \(C_\chi\). Finite Fourier inversion and the fixed-progression prime number theorem give \(\varphi(q)\sum_a u(a)^2=E_q\). The unnormalized equal-class pair product is \(\sum_a u(a)^2\) and its raw mass is \(1/\varphi(q)\). Each endpoint of the equal-class sample has the original unrestricted marginal in the limit, including for all continuous polynomial-growth tests. Expanding the square of the difference gives \(2V-2E_q\). [Fourier coefficients](ThetaGapFourierCoefficients.lean) · [Both endpoint marginals](ThetaSameClassMarginals.lean) · [General additive gap formula](PRIME-GAP-MODULI.md)

For a modulus divisible by an odd prime power \(p^k\), there exists a primitive odd character of conductor \(p^k\) with nonzero coefficient. A missing digit therefore leaves a fixed positive amount of variance. Conversely Parseval approximates the full variance by finitely many positive modes, all of odd conductor. Including those conductors recovers the variance to arbitrary precision. For a fixed modulus, sum the raw signed products over all gap residues. This sum is zero. The zero gap has mass \(1/\varphi(q)\) and normalized product \(E_q\), so the remaining prime pairs have weighted mean \(-E_q/(\varphi(q)-1)\). Some compatible nonzero class attains at most this mean. Reversal preserves both its product and its mass. [Prime-power digits](MODEL-PERIODS.md) · [Signed gap argument](ThetaCompatibleGapSigns.lean)

The Lean statements retain the ordinary per-length prime-count estimate in fixed progressions. Koukoulopoulos's Theorem 1.2 supplies this input for the range stated above. Fixed-progression PNT is discharged in the documented bridge. The result concerns prime pairs with displacements up to \(H\) and a prescribed congruence. The pointwise sign at an individual exceptional prime and correlations at a single fixed integer displacement remain open here. Searches of the paper, DeepMind, LTS, OMA and the independent Hardy-sum reduction found no matching prime-pair statement on 2026-11-28. [Ordinary short-interval input](https://arxiv.org/pdf/1405.6592#page=3) · [Berndt et al.](https://arxiv.org/abs/2501.03234) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [LTS step](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_4_2.R1.H1) · [OMA finite certificate](https://github.com/lefttosolve2/open-math-agents/pull/34398) · [Independent Hardy-sum identity](https://github.com/umaia1234/agentic-conjectures/pull/65)

```lean
import ThetaGapBiasClassification
import ThetaPNTCorollaries

/-! Results for the original nearby prime pair sample, discharging the global PNT. -/
namespace Arxiv.«2501.03234».ThetaCongruentPrimeSpreadPNT
open ThetaAlmostPrimeDistribution ThetaPNTCorollaries

theorem spread (h : DistributionInput) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) :
    ThetaCongruentPrimeSpread.Statement θ := ThetaCongruentPrimeSpread.original h progression_mangoldt hθ ht

theorem signs (h : DistributionInput) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) :
    ThetaGapBiasClassification.Statement θ := ThetaGapBiasClassification.original h progression_mangoldt hθ ht

#print axioms spread
#print axioms signs
end Arxiv.«2501.03234».ThetaCongruentPrimeSpreadPNT
```

Codex assisted with the derivation and Lean formalization.
