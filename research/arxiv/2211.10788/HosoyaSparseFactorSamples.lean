import HosoyaPrimeSampleLogCount

/-! Prime divisors contributed by complete prime-index terms and cofactor
concentration in arbitrary sparse samples. -/

namespace Arxiv.«2211.10788».SparseFactors
open Finset Filter Real FactorMass
open scoped Topology

/-- The support count uses distinct primes and only finite witnesses:
the prime index is at most log₂ X and its entire value is at most X. -/
theorem prime_index_divisors_lower : ∀ᶠ X : ℕ in atTop,
    log (X:ℝ) ≤ 8704*((primeIndexDivisors X).card:ℝ)*log (log X) := by
  let B (X : ℕ) := Nat.log 2 X / 32
  have grow : Tendsto B atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (2^(32*b))).mono fun X h => by
      have large := Nat.le_log_of_pow_le (by decide : 1<2) h
      exact (Nat.le_div_iff_mul_le (by decide : 0<32)).mpr (by simpa [Nat.mul_comm] using large)
  filter_upwards [grow.eventually prime_index_band_lower,grow.eventually_ge_atTop 1,eventually_ge_atTop 2] with X bound hn hx
  let N := B X
  let l := Nat.log 2 X
  have dn : 32*N≤l := by simpa [N,B,l,Nat.mul_comm] using Nat.div_mul_le_self (Nat.log 2 X) 32
  have top : l<32*(N+1) := by dsimp [l,N,B];omega
  have np : 0<N := hn
  have hlim := Nat.pow_log_le_self 2 (by omega : X≠0)
  have limit : 2^(16*N+3)≤X := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16*N+3≤l)).trans hlim
  have core := bound X limit
  change (N:ℝ) ≤ 136*((primeIndexDivisors X).card:ℝ)*log (16*N:ℕ) at core
  have lower := log_le_log (by positivity : 0<(2:ℝ)^l)
    (by exact_mod_cast hlim : (2:ℝ)^l≤X)
  rw [log_pow] at lower
  have upper := log_le_log (by exact_mod_cast (show 0<X by omega) : 0<(X:ℝ))
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le : (X:ℝ)≤(2:ℝ)^(l+1))
  rw [log_pow] at upper
  have half : (1:ℝ)/2≤log 2 := by linarith [log_two_gt_d9]
  have one : log (2:ℝ)≤1 := by linarith [log_two_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg l)
  have h₂ := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (l+1))
  have dnr : 32*(N:ℝ)≤l := by exact_mod_cast dn
  have cap : ((l+1:ℕ):ℝ)≤64*N := by exact_mod_cast (by omega : l+1≤64*N)
  have realBound : log (X:ℝ)≤64*N := by linarith only [upper,h₂,cap]
  have small : ((16*N:ℕ):ℝ) ≤ log X := by
    push_cast
    linarith only [dnr,h₁,lower]
  have logcomp := log_le_log (by exact_mod_cast (Nat.mul_pos (by decide : 0<16) np) : 0<((16*N:ℕ):ℝ)) small
  have final := mul_le_mul_of_nonneg_left logcomp (by positivity : 0≤136*((primeIndexDivisors X).card:ℝ))
  linarith only [core,final,realBound]

/-- Each term keeps a cofactor supported off the chosen bank. At most 16|S|/ε
sites lose more than an ε fraction of their logarithm. -/
theorem cofactor_exceptions {f : ℕ → ℕ} (bounds : FibonacciSupportBounds f)
    {r d N : ℕ} (hd : 0<d) (hn : 0<N) (T S : Finset ℕ) (inside : T⊆Ico N (N+N))
    (ε : ℝ) :
    ε*((T.filter fun t => log (cofactor S (f (r+d*t))) < (1-ε)*log (f (r+d*t))).card:ℝ)
      ≤ 16*(S.card:ℝ) := by
  classical
  apply share_count bounds hd hn _ S (filter_subset _ _ |>.trans inside) ε
  intro t ht
  exact le_of_lt (lt_of_not_ge (fun h => (not_lt_of_ge (large_cofactor_of_share_le h)) (mem_filter.mp ht).2))

theorem canonical_prime_assignment {r d N : ℕ} (hd : 0<d) (hn : 0<N) (T : Finset ℕ)
    (inside : T⊆Ico N (N+N)) :
    ∃ h : T → ℕ, (∀ t, (h t).Prime ∧ h t∣lucasFibonacciSum (r+d*t)) ∧
      ∀ p, (univ.filter fun t : T => h t=p).card≤16 :=
  prime_assignment upper_support_bounds hd hn T inside

#print axioms prime_index_divisors_lower
#print axioms cofactor_exceptions
#print axioms canonical_prime_assignment

end Arxiv.«2211.10788».SparseFactors
