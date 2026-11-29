# Arbitrary-order reconstruction from signed Hardy row moments

## Kernel replay

Lean 4.33.1 checked 28 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 417 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 427 notebook sources and 1202 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

For \(1\le h<p\) even, set \(y_h=S'(h,p)/p\), where \(S'\) is the canonical Hardy row. Write \(M_p(s)=\sum_h y_h|y_h|^s\), \(A(s)=\sum_{n\ge1,\ n\ {\rm odd}}n^{-(1+s)}\), and \(D\) for the limiting prime mean of \(S(p)/p-\frac12\log p\). Fix any integer \(k\ge1\). For \(d>0\), form the prediction
\[
 P_{k,d}(p)=\tfrac12\log p+D+
 \sum_{j=1}^{k}(-1)^{j+1}\binom{k}{j}\bigl(M_p(jd)-A(jd)\bigr).
\]
All \(k\) moments use the same prime as the target. The ordinary-prime mean square of \(S(p)/p-P_{k,d}(p)\) has a limit \(v_k(d)\) with \(0<v_k(d)\le C_k d^{2k}\). On each fixed reduced class \(r\bmod q\), its class-normalized limit satisfies \(0<v_{k,q,r}(d)\le\varphi(q)C_k d^{2k}\). The constant depends only on \(k\). At every fixed positive \(d\), each class error law has a continuous strictly increasing CDF and gives the limiting prime frequencies for every Borel set with countable boundary. [Prime theorem](ThetaHardyExtrapolatedPrediction.lean) · [Canonical sums](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2)

The first two moments, at degrees \(d\) and \(2d\), give a root mean square error \(O(d^2)\) by using \(2(M_p(d)-A(d))-(M_p(2d)-A(2d))\). The single-degree estimate gives \(O(d)\). These bounds take the prime limit at fixed degrees before \(d\) tends to zero. The dependence on \(k\) leaves the behavior at fixed \(d\) as \(k\) grows for a separate estimate. [Single-degree estimate](MELLIN-RECONSTRUCTION.md)

Fraser derives an asymptotic for the prime sum. Matt Gaiser’s accepted OMA proof treats the pinned eventual-growth conjecture. Here the prediction error is measured after using several signed Hardy row moments at the same prime. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## The product layers

The multiplier on product layer \(n\) equals
\[
 \sum_{j=1}^k(-1)^{j+1}\binom{k}{j}n^{-jd}
   =1-(1-n^{-d})^k .
\]
Let \(T_n\) be the unsmoothed \(L^2\) cutoff and \(Y\) its limit. Summation by parts expresses the error using \(T_n-Y\) against the nonnegative increments of \((1-n^{-d})^k\), together with the vanishing terminal term. On the block \(b^i\le n<b^{i+1}\), with \(b\) fixed, the cutoff error is \(O(2^{-i})\) and the total increment is at most \(d^k((i+1)\log b)^k\). The sum of \((i+1)^k 2^{-i}\) converges, giving the \(O_k(d^k)\) bound in Haar \(L^2\). [Multiplier identity](ThetaHardyBinomialWeights.lean) · [Block estimate](ThetaHardyBinomialBlocks.lean) · [Haar norm bound](ThetaHardyBinomialRate.lean)

An actual prime fourth moment bound allows the mean square to pass to the limit, including after conditioning on a residue class. The binomial predictor is an affine function of finitely many positive row moments. The previously proved prediction-error law supplies atomlessness, full support, and a strictly positive limiting risk. The pinned eventual-growth statement accepted in the OMA proof implies positivity for all sufficiently large primes. [Prime transfer](ThetaRepresentedPrimeRisk.lean) · [Prediction-error laws](ATOMLESS-HARDY-PREDICTION-ERRORS.md) · [DeepMind reductions](https://github.com/google-deepmind/formal-conjectures/issues/7589)

The related Hardy-sum literature includes even power means of individual Hardy sums and their residue distributions. Here the finite signed row reconstruction targets the canonical double sum over primes. [Liu–Zhang](https://doi.org/10.18910/10379) · [Lägeler](https://arxiv.org/abs/2207.04828)

The following ordinary-prime specialization supplies the fixed-progression prime number theorem used in the source modules. Codex assisted with the proof and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyExtrapolatedPrediction
import ThetaPNTCorollaries

/-! Every positive extrapolation order gives the corresponding ordinary-prime root mean square rate. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyExtrapolationPNT
open ThetaHardyBinomialResidual ThetaSmoothPredictionErrors ThetaDyadicLaw ThetaNaturalPrimeMeans

theorem classes {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d → ∀ {q r : ℕ},0<q → r<q → r.Coprime q →
      ∃ (ν : ProbabilityMeasure ℝ) (v : ℝ),classLaw q r (discrepancy k d) ν ∧
        0<v ∧ v≤q.totient*(C*d^(2*k)) ∧
        Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 v) :=
  ThetaHardyExtrapolatedPrediction.classes ThetaPNTCorollaries.progression_mangoldt hk

theorem original {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d → ∃ v : ℝ,0<v ∧ v≤C*d^(2*k) ∧
      Tendsto (primeMean (fun p => discrepancy k d p^2)) atTop (𝓝 v) :=
  ThetaHardyExtrapolatedPrediction.original ThetaPNTCorollaries.progression_mangoldt hk

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyExtrapolationPNT
```
