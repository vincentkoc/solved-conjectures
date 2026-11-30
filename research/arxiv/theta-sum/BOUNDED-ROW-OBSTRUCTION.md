# Fixed numbers of original rows and the theta residual

Write \(R(p)=S(p)/p-\tfrac12\log p\). Fix a row budget \(B\) and a countable compact set \(K\subset\mathbb R\) of corrections. For every \(\varepsilon>0\), there is a \(\delta>0\) such that for all sufficiently large \(X\), fewer than \(\varepsilon\pi(X)\) primes \(p\le X\) admit a correction \(c\in K\) and a subset \(A\) of at most \(B\) canonical even row indices for which
\[
 \left|R(p)-c-\frac1p\sum_{h\in A}S'(h,p)\right|\le\delta.
\]
The choice of rows and correction may depend on all the data at that prime. For any tolerance \(t(p)\) tending to zero in prime density, the proportion admitting an approximation within \(t(p)\) tends to zero. Both rates use the actual prime count as denominator. [Feasible choices and prime estimates](ThetaHardyBoundedRowObstruction.lean) · [Original DeepMind rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Consequently, if a selector \(A_p\) reconstructs \(R(p)\) with error tending to zero in prime density using the signed subtotal divided by \(p\) and a correction \(g(|A_p|)\), then \(|A_p|\) must tend to infinity in prime density. This holds for every function \(g:\mathbb N\to\mathbb R\). More generally, the corrections on each bounded-count level can range over its own countable compact subset of the reals. The bound permits a different positive tolerance for each \(B,K,\varepsilon\). The earlier explicit double-logarithmic cutoff gives one reconstruction with growing cardinality. [Necessity](ThetaHardyBoundedRowObstruction.lean) · [Sparse reconstruction](SPARSE-HARD-CUTOFF-RECONSTRUCTION.md)

## Signed reciprocal values

Let \(V=\{0\}\cup\{\pm1/n:n\ge1\}\). For every odd prime and every chosen set \(A\) of original even rows, there is an \(a\) in the \(|A|\)-fold sum of \(V\) such that
\[
 \left|\sum_{h\in A}S'(h,p)-pa\right|
 \le |A|\bigl(4\lfloor\sqrt p\rfloor+2\bigr).
\]
Indeed, each row admits a primitive Farey approximation with numerator and denominator at most \(\lfloor\sqrt p\rfloor\). Its main contribution divided by \(p\) is zero or a signed reciprocal. Hence at bounded cardinality the candidate values approach a fixed compact countable set, even after adding the corrections in \(K\). Its mass under the atomless limiting law is zero. Portmanteau bounds the prime frequencies of closed neighborhoods, whose limiting measure decreases to zero as their radius shrinks. [Uniform subtotal approximation](ThetaHardyBoundedRowGeometry.lean) · [Compact countable sums](ThetaHardyBoundedRowValues.lean) · [Closed neighborhoods](ThetaHardyCountableObstruction.lean) · [Atomless residual law](ThetaAtomlessResidualLaw.lean)

Liu and Zhang estimate even moments of Hardy rows. Lägeler treats individual Hardy values using continued fractions. The preceding notebook moment-predictor estimates depend on the moments of the whole row sample. The observable here allows arbitrary unweighted signed subsums of bounded cardinality. Pointwise positivity of \(S(p)\) remains open. Codex assisted with the formalization. [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Lägeler](https://doi.org/10.1007/s12188-024-00283-3) · [Moment predictors](MAXIMAL-HARDY-RECOVERY.md) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA harmonic block](https://github.com/lefttosolve2/open-math-agents/pull/6519) · [Left to Solve](https://lefttosolve.com/api/solved)

Fraser gives a pointwise asymptotic for the full theta sum, and Matt Gaiser supplies an OMA proof of its eventual lower bound. The obstruction here concerns the centered order-one residual and arbitrary choices of boundedly many original rows. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## Kernel replay

Lean 4.33.1 checked 311 modules in fresh kernel processes, including all new sources, the pinned DeepMind statement, fifteen external PNT modules and both documented bridges. Signed predecessor replay receipts matched source, object and transitive imports for 161 further notebook modules. The closure covers 454 notebook sources and 1215 distinct standard-only axiom reports. The canonical source and its 281 transitive FC imports matched the pinned Git blobs. Four upstream objects affected by a later FC change had independent rebuild and kernel receipts at the pin.

## Ordinary-prime specialization

The main notebook declaration takes the progression prime number theorem as input. The following adapter supplies it from the pinned Wiener proof. [Verified PNT source, revision and adapter](NATURAL-PRIME-MEAN.md)

```lean
import ThetaHardyBoundedRowObstruction
import ThetaPNTCorollaries

/-! Fixed-row anti-concentration with the progression input discharged by the Wiener theorem. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundedRowSource
open ThetaHardyBoundedRowObstruction (feasible proportion)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)
open ThetaSignedRowRemainder (evenRows)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaCharacterPrimeMeans (residual)

theorem small_ball (B : ℕ) {K : Set ℝ} (compact : IsCompact K) (count : K.Countable) {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ X : ℕ in atTop,proportion (feasible B K δ) X<ε :=
  ThetaHardyBoundedRowObstruction.small_ball ThetaPNTCorollaries.progression_mangoldt B compact count he

theorem shrinking (B : ℕ) {K : Set ℝ} (compact : IsCompact K) (count : K.Countable)
    {t : ℕ → ℝ} (tol : Tendsto t ordinary (𝓝 0)) : zeroDensity (fun p => feasible B K (t p) p) :=
  ThetaHardyBoundedRowObstruction.shrinking ThetaPNTCorollaries.progression_mangoldt B compact count tol

theorem necessary (A : ℕ → Finset ℕ) (c : ℕ → ℝ) (rows : ∀ p,p.Prime → A p⊆evenRows p)
    (correction : ∀ B : ℕ,∃ K : Set ℝ,IsCompact K ∧ K.Countable ∧ ∀ p,p.Prime → (A p).card≤B → c p∈K)
    (accurate : Tendsto (fun p => residual p-(c p+signedRows p (A p)/(p:ℝ))) ordinary (𝓝 0)) :
    Tendsto (fun p => (A p).card) ordinary atTop :=
  ThetaHardyBoundedRowObstruction.necessary ThetaPNTCorollaries.progression_mangoldt A c rows correction accurate

theorem count_centering (A : ℕ → Finset ℕ) (g : ℕ → ℝ) (rows : ∀ p,p.Prime → A p⊆evenRows p)
    (accurate : Tendsto (fun p => residual p-(g (A p).card+signedRows p (A p)/(p:ℝ))) ordinary (𝓝 0)) :
    Tendsto (fun p => (A p).card) ordinary atTop :=
  ThetaHardyBoundedRowObstruction.count_centering ThetaPNTCorollaries.progression_mangoldt A g rows accurate

end Arxiv.«2501.03234».ThetaHardyBoundedRowSource
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowSource.small_ball
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowSource.shrinking
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowSource.necessary
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowSource.count_centering
```
