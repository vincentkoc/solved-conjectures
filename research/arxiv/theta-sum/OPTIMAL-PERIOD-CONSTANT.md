# Sharp constant for predicting the prime theta residual with a bounded period

Put \(R(p)=S(p)/p-\tfrac12\log p\). For an integer \(B\ge1\), let \(E_B\) be the smallest limiting prime mean of \((R(p)-g(p))^2\) over all real periodic functions \(g\) with a period \(m\le B\). The predictor is fixed before taking the prime mean. Every candidate has a limit, and a predictor attains \(E_B\) for each \(B\). The sharp asymptotic is
\[
 E_B\sim\frac{D}{\log B\log\log B},\qquad 3.145<D<3.165.
\]
For \(m_Y=\operatorname{lcm}(1,\dots,Y)\), the least limiting error \(E(m_Y)\) satisfies \(Y\log Y\,E(m_Y)\to D\) and \(E(m_Y)/E_{m_Y}\to1\). Thus the lcm period is asymptotically optimal even against arbitrary periodic predictors at the same budget. [Original \(S\)](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Previous order estimate](https://github.com/vincentkoc/solved-conjectures/pull/258) · [Fixed-period bounds](https://github.com/vincentkoc/solved-conjectures/pull/549) · [Optimal prediction theorem](ThetaOptimalPeriodPrediction.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 199 modules, including the 181 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 681 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The sharp constant

Let \(K\) be the prime-conductor constant, \(M(n)\) the normalized model of conductor \(n\), and \(A(n)\) the squared mass at that exact conductor. Writing \(g_t=(1-t^{-2})^{-2}/H_t\), \(f_t=1-(t-1)^{-2}\), with \(H_t\) as in the evaluation of \(K\), one has
\[
 D=\sum_{n\ge1}\frac{M(n)}{n^2}
 =K\prod_{t\text{ odd prime}}\left(1+\frac{g_tf_t}{t^2}
                        +\frac{g_t}{t^2(t^2-1)}\right).
\]
The two nonconstant terms arise from valuation one and all higher valuations. The normalized product through \(t\le T\) is a lower bound. Multiplying it by \(T/(T-1)\) gives an upper bound for \(T>1\). The numerical certificate uses exact rational arithmetic through \(T=256\) and the independent bounds on \(K\). [Conductor model](CONDUCTOR-SHARP-EXTREMA.md) · [Prime-conductor factors](PRIME-CONDUCTOR-EULER-PRODUCT.md) · [Local Euler calculation](ThetaPredictionEulerFactors.lean) · [Certificate](ThetaPredictionConstantCertificate.lean)

## Why the lcm attains the optimum

The exact error of the best period-\(m\) predictor is the sum of all \(A(q)\) with \(q\nmid m\). Multiplying by a large prime \(p\) changes \(M(n)\) by at most \(16K/p^2\), uniformly in \(n\). Together with the uniform conductor asymptotic, this gives \(p^2\sum_{n\ge1}A(np)\to D\). The prime number theorem and summation by parts then give a tail of size \(D/(Y\log Y)\) for \(p>Y\). For the lcm upper bound the remaining omitted prime powers contribute \(O(Y^{-5/4})\). Indeed the first omitted power of a prime \(p\le Y\) exceeds \(Y\) and is at least \(p^2\). [Multiples of a prime](ThetaPrimeDivisibleMass.lean) · [Small prime powers](ThetaSmallMissingPowerMass.lean) · [LCM limit](ThetaLCMPredictionLimit.lean)

For the lower bound, first keep only \(A(np)\) with cofactor \(n\le d\) and omitted prime \(p>d\). These contributions are disjoint across primes. If \(\log m\) fits within the sum of \(\log p\) for \(T\le p\le Y\), then each included prime above \(Y\) costs at least as much as an omitted prime of that interval and has smaller reciprocal-square weight. Exchanging the two sets bounds the missing prime weight below by the whole tail above \(Y\). Letting \(d\) grow recovers \(D\). The prime number theorem gives \(\log m_Y\sim Y\) and an interval cost asymptotic to \(Y\). Taking \(Y=\lfloor a\log B\rfloor\) on the two sides of \(a=1\) proves the optimized limit. [Disjoint cofactors](ThetaDisjointPrimeCofactors.lean) · [Prime cost exchange](ThetaPeriodPrimeExchange.lean) · [Budget lower bound](ThetaBudgetOmittedPrimes.lean)

## Canonical scope

The original prediction statements concern the arithmetic sum of Berndt, Bhat, Meyer, Xie and Zaharescu. Their pointwise positivity and lower-growth assertions at every sufficiently large prime remain open. The notebook proves the prediction result from its fixed-progression PNT predicate. The following bridge supplies that predicate from the pinned Wiener proof. [Authors' paper](https://arxiv.org/abs/2501.03234) · [Canonical projection](ThetaConductorPredictionError.lean) · [PNT bridge](NATURAL-PRIME-MEAN.md) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [DeepMind sign reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

```lean
import ThetaPNTCorollaries
import ThetaOptimalPeriodPrediction
import ThetaPredictionConstantCertificate

/-! Sharp rate, coefficient, attainment, and LCM efficiency for prediction of the original prime residual. -/
namespace Arxiv.«2501.03234».ThetaOptimalPeriodPredictionPNT
open Filter Topology Real ThetaPrimeDivisibleMass ThetaOptimalPeriodLoss ThetaDisjointPrimeCofactors
open ThetaOptimalPeriodPrediction ThetaPeriodMeans

theorem original :
    3145/1000 < constantSum ∧ constantSum < 3165/1000 ∧
    Tendsto (fun B : ℕ => (log B*log (log B))*best B) atTop (𝓝 constantSum) ∧
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*missing (Nat.lcmUpto Y)) atTop (𝓝 constantSum) ∧
    Tendsto (fun Y => missing (Nat.lcmUpto Y)/best (Nat.lcmUpto Y)) atTop (𝓝 1) :=
  ⟨ThetaPredictionConstantCertificate.original.1,ThetaPredictionConstantCertificate.original.2,
    (ThetaOptimalPeriodPrediction.original ThetaPNTCorollaries.progression_mangoldt).2.1,
    (ThetaOptimalPeriodPrediction.original ThetaPNTCorollaries.progression_mangoldt).2.2,
    ThetaOptimalPeriodPrediction.efficient ThetaPNTCorollaries.progression_mangoldt⟩

theorem optimal {B : ℕ} (hb : 0 < B) :
    (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ g : ℕ → ℝ, OnMod m g ∧ Tendsto (sampleError g) atTop (𝓝 (best B))) ∧
    ∀ m : ℕ, 0 < m → m ≤ B → ∀ g : ℕ → ℝ, OnMod m g → ∃ L : ℝ,
      best B ≤ L ∧ Tendsto (sampleError g) atTop (𝓝 L) :=
  ThetaOptimalPeriodPrediction.optimal ThetaPNTCorollaries.progression_mangoldt hb

#print axioms original
#print axioms optimal
end Arxiv.«2501.03234».ThetaOptimalPeriodPredictionPNT
```
