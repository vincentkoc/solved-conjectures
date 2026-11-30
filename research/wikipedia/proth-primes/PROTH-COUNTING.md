# Proth prime counts by exponent and size

Let \(P(X)\) count primes \(p\le X\) for which \(p=k2^e+1\), \(k\) odd, \(e\ge1\), and \(k<2^e\). For every integer \(X\ge4^{32}\),
\[
 P(X)\log X\le9728\sqrt X.
\]
Consequently \(P(x)=O(\sqrt{x}/\log x)\) for real \(x\to\infty\). Infinitude of Proth primes remains open. [Pinned predicate and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ProthPrime.lean)

## Counting exponent rows

For \(e\ge r\ge32\), in **any** interval of \(2^r\) consecutive nonnegative multipliers \(k\), the number for which \(1+k2^e\) is prime is at most \(384\cdot2^r/(r\log2)\). The proof applies the notebook’s affine prime sieve to a progression of step \(2^e\). Every odd sieving prime is coprime to that step. Taking \(z=2^{\lfloor r/16\rfloor}\) gives the stated logarithmic saving uniformly in \(e\) and the translation. The exponent of a Proth prime is uniquely determined by the 2-adic valuation of \(p-1\). [Affine sieve](../../arxiv/2211.10788/HosoyaRoughAffinePrimeCounts.lean) · [Underlying finite residue sieve](../../arxiv/1104.1579/CunninghamSelbergSieve.lean)

At \(X=4^t\), primes with exponent below \(t\) contribute at most the sum of their row counts, which is \(O(2^t/t)\) by geometric summation. All primes with exponent at least \(t\) lie in the **same** progression \(1+2^t k\) with \(k<2^t\), to which the same sieve applies. Interpolation between adjacent powers of four gives the bound for every cutoff.

Sun’s Conjecture 2.5(i) predicts \(P(X)\sim c\sqrt X/\log X\) for some \(3<c<4\). The upper estimate proves the predicted upper order. The existence and value of a limiting constant, and the unconditional matching lower estimate, remain open. [Sun, Conjecture 2.5(i)](https://arxiv.org/pdf/1208.2683#page=3)

Borsos, Kovács, and Tihanyi derive exact counts for the underlying Proth numbers and numerical bounds for the reciprocal sum of Proth primes. The upper counting order above uses an upper-bound sieve. The desk reduction expresses infinitude through unbounded cumulative counts. The known primality criterion concerns individual candidates. [Reciprocal sums](https://doi.org/10.1007/s11139-021-00536-2) · [Desk count reduction](https://github.com/lefttosolve2/open-math-agents/pull/119209) · [Primality criterion](https://github.com/google-deepmind/formal-conjectures/pull/8249)

## Later OEIS declaration

Thomas Ordowski’s row conjecture in OEIS A134876 concerns the following count. The later DeepMind file counts odd \(k<2^n\) giving prime \(k2^n+1\). Its count equals the full exponent row by definition. For \(n\ge32\), the ratio in its conjecture is at most \(768\). If that ratio tends to one, then for each fixed \(0<c<1/2\) and all sufficiently large \(X\), \(P(X)\log X\ge c\sqrt X\). This conditional bound combines with the unconditional upper bound to put the cumulative count between positive constant multiples of \(\sqrt X/\log X\). [Later source used for comparison](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/OEIS/134876.lean)

Independent Lean 4.33.1 replay checked 15 fresh objects and 35 named axiom reports, including the later source comparison. The reports use only `propext`, `Classical.choice`, and `Quot.sound`.

In `ProthPrime.Counting`, the declarations `value_bound`, `prime_count_isBigO`, `dyadic_sieve`, `row_bound`, and `lower_transfer` give the bounds. The declaration `original_type` checks the pinned infinitude statement. With `runner` the absolute path to this notebook’s `scripts/replay-research`, run in the pinned checkout.

```sh
lake env python3 "$runner" ProthRowLowerTransfer
```

The comparison below uses the A134876 blob `418a3b34c64c322d8c5a873ee173f1fff1f22958` on the same Lean environment.

```lean
import ProthRowLowerTransfer
import FormalConjectures.OEIS.«134876»

/-! # Comparison with the later A134876 formalization -/

namespace ProthPrime.OeisComparison
open Real Filter ProthPrime.Counting
open scoped Topology

theorem count_eq (n : ℕ) : OeisA134876.a n = (row n (2^n)).card := rfl

theorem normalized_upper {n : ℕ} (hn : 32 ≤ n) :
    (OeisA134876.a n:ℝ) / ((2:ℝ)^n / (2*log 2*(n:ℝ))) ≤ 768 := by
  rw [count_eq,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [row_bound hn]

theorem original_type : (type_of% OeisA134876.proth_prime_count_asymptotic) ↔
    Filter.Tendsto (fun n : ℕ =>
      (OeisA134876.a n:ℝ) / ((2:ℝ)^n/(2*log 2*(n:ℝ)))) Filter.atTop (nhds 1) := Iff.rfl

/-- The later row conjecture would give a positive lower bound at every size. -/
theorem global_lower_of_row_law (law : type_of% OeisA134876.proth_prime_count_asymptotic)
    {c : ℝ} (hc : 0 < c) (hhalf : c < 1/2) :
    ∀ᶠ X : ℕ in atTop, c*sqrt X ≤ ((primeValues X).card:ℝ)*log X := by
  apply lower_transfer hc
  have h := (tendsto_order.mp (original_type.mp law)).1 (2*c) (by linarith)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  have lpos : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [div_div_eq_mul_div,lt_div_iff₀ (by positivity),count_eq] at h
  linarith only [h]

#print axioms ProthPrime.OeisComparison.global_lower_of_row_law
#print axioms ProthPrime.OeisComparison.count_eq
#print axioms ProthPrime.OeisComparison.normalized_upper
#print axioms ProthPrime.OeisComparison.original_type
end ProthPrime.OeisComparison
```
