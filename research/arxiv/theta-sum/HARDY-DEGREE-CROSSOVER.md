# The degree scale of theta reconstruction from Hardy moments

## Kernel replay

Lean 4.33.1 checked 31 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 433 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 446 notebook sources and 1242 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Fix \(d>0\) and an odd prime \(p\). Let \(E_{k,d}(p)=S(p)/p-P_{k,d}(p)\), where the binomial predictor \(P_{k,d}\) uses the signed row moments of degrees \(d,2d,\ldots,kd\) at that prime. The order of the two limits changes the answer. At fixed \(k\), take the prime-cutoff limit of the mean square and then let \(k\) grow. The answer is zero. Fix any cutoff \(X\ge3\) and let \(k\) grow first. The prime mean square tends to infinity. [Iterated limits](ThetaHardyOrderOfLimits.lean) · [Predictor and fixed-degree theorem](ODD-MOMENT-RECONSTRUCTION.md) · [Canonical signed sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Put \(\rho=k/p^d\), \(C_d=(1/d)^{1/d}\), and \(D\) equal to the limiting prime mean of \(S(p)/p-\tfrac12\log p\). For every \(k\ge1\) the signed error satisfies
\[
-C_d\rho^{-1/d}
\ \le\ E_{k,d}(p)-\frac{\log\rho}{2d}+D
\ \le\ 1+\frac1{2d}+C_d\rho^{-1/d}.
\]
As \(\rho\to\infty\) along any sequence of odd primes and degrees, including a fixed prime, the expression between the bounds tends to \(J_d=(\gamma+\log2)/2+\gamma/(2d)\). This gives the scale and sign of the growing prediction error. The transition regime with \(\rho\) bounded away from zero and infinity has explicit finite bounds. [Uniform bounds](ThetaHardyDegreeScale.lean) · [Supercritical asymptotic](ThetaHardySupercritical.lean)

The distribution in a whole prime window also has a simple limit. If \(k=k(X)\) and \(k(X)/X^d\to\infty\), the variable
\[
 E_{k(X),d}(p)-\frac{\log(k(X)/X^d)}{2d}+D-J_d
\]
over primes \(p\le X\) has an exponential limiting distribution of rate two. The same law holds in each fixed reduced class \(r\bmod q\), with the count normalized by the number of primes in the class up to \(X\). For **every** real \(t\) the proportion at least \(t\) tends to \(\min(1,e^{-2t})\). At \(d=2\) the input consists precisely of cubic and higher odd algebraic powers of the canonical normalized rows. [All thresholds](ThetaHardySupercriticalLaw.lean) · [Raw odd row powers](ThetaOddRowLatticePrediction.lean)

## Finite-prime identity and constant

For \(y_h=S'(h,p)/p\), summing over even \(1\le h<p\) gives \(\sum_h y_h=S(p)/p\). With \(A(s)=\sum_{n\ge1,\ n\ {\rm odd}}n^{-1-s}\), write \(B_k(d)=\sum_{j=1}^k(-1)^{j+1}\binom{k}{j} A(jd)\). The binomial theorem yields the exact error
\[
 E_{k,d}(p)=B_k(d)-\tfrac12\log p-D+\sum_h y_h(1-|y_h|^d)^k.
\]
The final sum is bounded in absolute value by \(p C_d k^{-1/d}\) since \(u^{1/d}(1-u)^k\le C_d k^{-1/d}\) on \([0,1]\). [Row identity](ThetaHardyCrossoverRows.lean)

The center \(B_k(d)\) is the positive sum over odd integers of \(f_k(x)=(1-(1-x^{-d})^k)/x\). Its integral from \(1\) to infinity equals \(H_k/d\). Comparing each odd-mesh interval against its two endpoint values leaves a quadrature error whose tail after \(N\) intervals is at most \(1/(2N+1)\), uniformly in \(k\). The fixed-mesh limit is the reciprocal sum over the first \(N\) odd integers minus \(\tfrac12\log(2N+1)\). This proves \(B_k(d)-(\log k)/(2d)\to J_d\). Related asymptotic estimates for finite differences of zeta values occur in Flajolet and Vepstas. [Odd center](ThetaHardyOddPowerCenter.lean) · [Uniform quadrature](ThetaHardyCrossoverQuadrature.lean) · [Constant](ThetaHardyCenterAsymptotic.lean) · [Flajolet–Vepstas](https://arxiv.org/abs/math/0611332)

For \(k(X)/X^d\to\infty\), the centered error differs from \(\tfrac12\log(X/p)\) by \(o(1)\) uniformly over odd primes \(p\le X\). The prime number theorem in progressions gives relative count \(a+o(1)\) below \(\lfloor aX\rfloor\) for \(0<a\le1\). The cutoff comparison accounts for the exceptional prime two before taking the limit. The result concerns the estimator for the original signed sum. [Uniform approximation](ThetaHardySupercriticalWindow.lean) · [Prime dilation](ThetaPrimeCutoffDilation.lean) · [Finite count comparison](ThetaHardyCrossoverCounts.lean) · [Source paper](https://arxiv.org/abs/2501.03234) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA partial](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Fraser gives an asymptotic for the canonical sum on primes, and Matt Gaiser’s accepted OMA proof addresses the pinned eventual-growth statement. Here the theorem concerns the signed prediction error as the degree varies at the same prime. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## Ordinary-prime specialization

The finite-prime identity and asymptotic in \(k/p^d\) are unconditional in the main files. The progression count and prime-first mean-square limit use the [Wiener progression theorem](NATURAL-PRIME-MEAN.md) through the following bridge.

```lean
import ThetaHardySupercriticalLaw
import ThetaPNTCorollaries

/-! Ordinary-prime instances for the mean-square limits and the full supercritical tail law. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyCrossoverPNT
open ThetaHardyDegreeScale ThetaHardyOrderOfLimits ThetaHardyCrossoverCounts

theorem iterated {d : ℝ} (hd : 0<d) :
    Tendsto (fun k => limUnder atTop (risk d k)) atTop (𝓝 0) ∧
      ∀ X : ℕ,3≤X → Tendsto (fun k => risk d k X) atTop atTop :=
  ThetaHardyOrderOfLimits.original ThetaPNTCorollaries.progression_mangoldt hd

theorem exponential {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) {k : ℕ → ℕ} (h : Tendsto (fun X => ratio d (k X) X) atTop atTop)
    (t : ℝ) : Tendsto (fun X => frequency q r d (k X) X t) atTop (𝓝 (min 1 (exp (-2*t)))) :=
  ThetaHardySupercriticalLaw.original ThetaPNTCorollaries.progression_mangoldt hq hr hu hd h t

#print axioms iterated
#print axioms exponential
end Arxiv.«2501.03234».ThetaHardyCrossoverPNT
```
