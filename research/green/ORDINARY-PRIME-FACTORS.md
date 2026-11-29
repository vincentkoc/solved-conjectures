# Root spectra at a fixed number of prime factors

Fix \(r\ge1\). Count squarefree integers \(k\le X\) with exactly \(r\) prime factors, giving each integer the same weight. For a proportion tending to one, there is a row \(B\) of size \(k\) in a binary space of order at most \(2^{r+1}k\), with exactly one element missing from \(B+B\). Set \(D=\{(0,0)\}\cup(\{1\}\times B)\). Every factorization \(ab=k\) occurs as the two fibre sizes of a root of \(D+D\), and the cardinalities of all roots are precisely the \(2^{r-1}\) distinct integers \(a+k/a\) for \(a\mid k\).

For \(r\ge2\), the proportion of the eligible squarefree population failing the stated row condition has order \(1/\log\log X\). Both constants may depend on \(r\). For \(r=1\), every prime at least 11 satisfies the condition. [Geometric condition](reciprocal-prime-sampling/Green51PrimeTupleRealizations.lean) · [Conditional frequency](ordinary-prime-factors/Green51ConditionalRootSpectrum.lean) · [Sharp order](ordinary-prime-factors/Green51SharpOrdinarySpectra.lean)

Write \(H_X=\sum_{p\le X}1/p\). Grouping reciprocal-weighted prime tuples by their product controls the reciprocal mass of the shorter exceptional products. Adjoining a larger prime in a suitable interval gives disjoint columns of realized sizes. For the upper bound, remove the largest prime. If the shorter product already succeeds, a failure needs another large prime factor or a small total product. Together these estimates give, up to positive constants depending only on \(r\),
\[
 \#\{\text{squarefree products of }r\text{ primes through }X\}
   \asymp_r \frac{X H_X^{r-1}}{\log X},\qquad
 \#\{\text{failures through }X\}\asymp_r\frac{X H_X^{r-2}}{\log X}
 \quad(r\ge2).
\]
The population estimate has the classical Landau order. The second estimate concerns the geometric root condition. Its lower bound comes from doubling a realized odd row size with one fewer prime factor. A nonmaximum root cannot have a fibre of size two. [Largest factors](ordinary-prime-factors/Green51LargestPrimeFactor.lean) · [Counting columns](ordinary-prime-factors/Green51PrimeProductColumns.lean) · [Forced failures](ordinary-prime-factors/Green51ForcedSmallPrimeFailures.lean) · [Landau's counting theorem, Theorem 1.3](https://www.m-hikari.com/imf/imf-2015/5-8-2015/p/jakimczukIMF5-8-2015-3.pdf)

The elementary bounds compare \(H_X\) with \(\log\log X\) from both sides. In the upper bound, each interval between \(2^{2^m}\) and \(2^{2^{m+1}}\) contributes at most four. The lower estimate uses the earlier Hosoya prime harmonic bound. [Comparison proof](ordinary-prime-factors/Green51PrimeHarmonicScale.lean) · [Prime harmonic lower bound](../arxiv/2211.10788/HosoyaPrimeHarmonicBounds.lean)

## Ordinary counting and replay

The following specialization supplies the prime number theorem from the pinned Wiener proof used in the exceptional row census. [Pinned bridge and replay](EXCEPTIONAL-ROW-SIZES.md)

```lean
import Green51SharpOrdinarySpectra
import Green51OrdinaryRootSizes

/-! Ordinary prime input supplied by the pinned Wiener theorem. -/

open Filter Green51OrdinaryPrimeSpectra Green51RootSizeSieve
open scoped Topology

theorem ordinary_root_spectrum_frequency {r : ℕ} (pos : 0<r) :
    Tendsto (missing_fraction r) atTop (𝓝 0) := ordinary_almost_primes ordinary_prime_count pos

theorem sharp_root_spectrum_failure (j : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      c ≤ Real.log (Real.log X)*missing_fraction (j+2) X ∧
        Real.log (Real.log X)*missing_fraction (j+2) X ≤ C :=
  sharp_log_log ordinary_prime_count j

#print axioms ordinary_root_spectrum_frequency
#print axioms sharp_root_spectrum_failure
```

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SharpOrdinarySpectra` in the pinned Formal Conjectures environment for the notebook proof. For the joint specialization, use the same writable snapshot and pinned PNT paths as in the exceptional-row census. Extract the Lean blocks from the theta natural-prime note, the exceptional-row census and this note into the snapshot's research directory, naming the modules `ThetaPNTCorollaries`, `Green51OrdinaryRootSizes` and `Green51OrdinaryPrimeFactorSpectra`. Run the same replay command on `Green51OrdinaryPrimeFactorSpectra` with the pinned PNT build and source paths present.
