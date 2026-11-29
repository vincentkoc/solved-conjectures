# The spacing threshold for prime theta reconstruction

## Kernel replay

Lean 4.33.1 checked 40 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 439 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 461 notebook sources and 1279 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

For \(k\ge1\) and \(d>0\), take the signed moments of the canonical Hardy rows at degrees \(d,2d,\ldots,kd\) at the same prime \(p\). Let \(P_{k,d}(p)\) be their binomial predictor and \(V_{q,r}(k,d)\) the limiting mean of \((S(p)/p-P_{k,d}(p))^2\) over primes \(p\equiv r\bmod q\), normalized by the number of such primes. This limit exists for each fixed pair \(k,d\). Along any family of pairs, \(V_{q,r}(k,d)\to0\) **if and only if** \(d/\log(k+1)\to0\). This holds separately for every fixed reduced class and for all primes. The prime cutoff tends to infinity first. The [degree versus prime-cutoff theorem](HARDY-DEGREE-CROSSOVER.md) treats the opposite order. [Spacing criterion and uniform lower bound](ThetaHardySpacingRisk.lean) · [All primes](ThetaHardySpacingTransition.lean) · [Pinned canonical sum and rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Write \(y_h=S'(h,p)/p\) for even \(1\le h<p\), \(M_p(s)=\sum_h y_h|y_h|^s\), \(A(s)=\sum_{n\ {\rm odd},\,n\ge1}n^{-1-s}\), and \(D\) for the prime mean of \(S(p)/p-\frac12\log p\). The predictor is
\[
P_{k,d}(p)=\tfrac12\log p+D+
 \sum_{j=1}^k(-1)^{j+1}\binom{k}{j}\bigl(M_p(jd)-A(jd)\bigr).
\]
For example, \(d=2\) uses powers \(3,5,\ldots,2k+1\). For every \(\delta>0\), a constant \(c(q,r,\delta)>0\) bounds the limiting mean square below simultaneously for all pairs with \(d/\log(k+1)\ge\delta\). This lower bound applies to this predictor. [Earlier fixed-spacing result](ODD-MOMENT-RECONSTRUCTION.md) · [Binomial weights](ARBITRARY-ORDER-HARDY-PREDICTIONS.md)

Let \(T_M\) be the centered Haar model truncated to product indices \(ub\le M\), and \(F\) the centered endpoint corresponding to \(S(p)/p-\frac12\log p-D\). Suppose \(k\to\infty\) and \(d/\log(k+1)\to a>0\). When \(a\log M<1<a\log(M+1)\), the predictor's centered Haar model tends in \(L^2\) to \(T_M\). At \(a=1/\log M\), \(M\ge2\), it differs by \(o_{L^2}(1)\) from
\[
T_{M-1}+\bigl[1-(1-M^{-d})^k\bigr](T_M-T_{M-1}).
\]
Thus even if the coefficient oscillates, only one product layer can contribute to the oscillation. If \(kM^{-d}\to v\in(0,\infty)\), that coefficient tends to \(1-e^{-v}\). Every such \(v\) occurs, for example at \(d(k)=\log(1+(k+1)/v)/\log M\). In each of the two cases with a limiting profile \(T\), the classwise prime risk tends to the strictly positive value \(\varphi(q)\|\mathbf1_{r\bmod q}(F-T)\|_2^2\). [Profiles](ThetaHardySpacingProfiles.lean) · [Critical schedules](ThetaHardyCriticalSpacing.lean) · [Transfer to prime risks](ThetaHardySpacingTransition.lean)

For sufficiency, the product weights are \(1-(1-n^{-d})^k\). They approach one on every fixed initial segment at vanishing relative spacing, while the \(L^2\) cutoff error is \(O(M^{-1/33})\). For necessity, positive relative spacing gives a common summable majorant for all the predictor models in that range. The centered theta residual exceeds every fixed level on a set of positive Haar measure in each reduced class. The critical profiles follow by normalizing \(\log(k n^{-d})\) by \(\log(k+1)\) and summing the finite initial segment. [Cutoff bound](ThetaHardyMovingCutoff.lean) · [Summable majorant](ThetaHardySparseModels.lean) · [Positive classwise error](ThetaHardyEndpointRiskFloor.lean) · [Source paper](https://arxiv.org/abs/2501.03234) · [Upstream reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Open Math Agents partial](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Fraser gives an asymptotic for the canonical sum on primes, and Matt Gaiser’s accepted OMA proof addresses the pinned eventual-growth statement. Here the theorem concerns recovery of the canonical sum from a varying grid of signed row moments. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## Ordinary-prime specialization

The represented prime risks use the progression prime number theorem. The [Wiener specialization](NATURAL-PRIME-MEAN.md) supplies the assumption for every fixed reduced progression and all primes.

```lean
import ThetaHardySpacingTransition
import ThetaPNTCorollaries

/-! Recovery at varying moment spacings and critical product profiles for ordinary primes. -/
noncomputable section
open Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardySpacingPNT
open ThetaHardyDegreeSpacing ThetaHardySpacingRisk ThetaHardyBinomialResidual ThetaNaturalPrimeMeans
open ThetaConditionalHaar ThetaProfiniteUnits ThetaHardyEndpointRows
open ThetaHardyEndpointDenominators ThetaHardyMellinPrimeEndpoint ThetaHardyResonantProjection

theorem classes {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {ι : Type*} {l : Filter ι} {k : ι → ℕ} {d : ι → ℝ} (hk : ∀ i,0<k i) (hd : ∀ i,0<d i) :
    Tendsto (fun i => risk q r (k i) (d i)) l (𝓝 0) ↔ Tendsto (fun i => spacing (k i) (d i)) l (𝓝 0) :=
  iff_spacing ThetaPNTCorollaries.progression_mangoldt hq hr hu hk hd

theorem original {ι : Type*} {l : Filter ι} {k : ι → ℕ} {d : ι → ℝ} (hk : ∀ i,0<k i) (hd : ∀ i,0<d i) :
    Tendsto (fun i => limUnder atTop (primeMean (fun p => discrepancy (k i) (d i) p^2))) l (𝓝 0) ↔
      Tendsto (fun i => spacing (k i) (d i)) l (𝓝 0) :=
  ThetaHardySpacingTransition.all_primes ThetaPNTCorollaries.progression_mangoldt hk hd

theorem critical {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q) {m : ℕ} (hm : 0< m)
    {v : ℝ} (hv : 0<v) {d : ℕ → ℝ} (hd : ∀ k,0<d k)
    (L : Tendsto (fun k => ThetaHardyResonantWeights.mass k (d k) (m+1)) atTop (𝓝 v)) :
    let w : ℝ := q.totient*‖mask q r (endpoint-transition m v)‖^2
    0<w ∧ Tendsto (fun k => risk q r k (d k)) atTop (𝓝 w) :=
  ThetaHardySpacingTransition.critical ThetaPNTCorollaries.progression_mangoldt hq hr hu hm hv hd L

#print axioms classes
#print axioms original
#print axioms critical
end Arxiv.«2501.03234».ThetaHardySpacingPNT
```
