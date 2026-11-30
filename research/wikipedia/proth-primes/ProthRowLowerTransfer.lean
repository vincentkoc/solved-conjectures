import ProthValueCount

/-! # Lower transfer from exponent counts to all Proth primes -/

open Finset Real Filter
open scoped Topology
namespace ProthPrime.Counting

theorem row_le_values {n : ℕ} (hn : 1 ≤ n) {X : ℕ} (hx : (2^n)^2 ≤ X) :
    (row n (2^n)).card ≤ (primeValues X).card := by
  classical
  let f (k : ℕ) := k*2^n+1
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^n) (Nat.add_right_cancel h)
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro p hp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
  obtain ⟨hklt,_,_⟩ := mem_filter.mp hk
  have lt : k*2^n < (2^n)^2 := by
    rw [pow_two];exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hklt) (by positivity)
  exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [f];omega),prime_iff_row.mpr ⟨n,hn,k,hk,rfl⟩⟩

/-- A row lower bound of the conjectured order propagates to every size cutoff. -/
theorem lower_transfer {c : ℝ} (hc : 0 < c)
    (rows : ∀ᶠ n : ℕ in atTop, c*(2:ℝ)^n ≤ ((row n (2^n)).card:ℝ)*(n*log 2)) :
    ∀ᶠ X : ℕ in atTop, c*sqrt X ≤ ((primeValues X).card:ℝ)*log X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp rows
  filter_upwards [eventually_ge_atTop (4^(T+1))] with X hX
  let n := Nat.log 4 X
  have hn : T+1 ≤ n := Nat.le_log_of_pow_le (by decide) hX
  have pos : 0 < X := lt_of_lt_of_le (by positivity : 0 < (4:ℕ)^(T+1)) hX
  have lo : (2^n)^2 ≤ X := by
    rw [pow_right_comm];exact Nat.pow_log_le_self 4 pos.ne'
  have hi : X ≤ (2^(n+1))^2 := by
    rw [pow_right_comm];exact (Nat.lt_pow_succ_log_self (by decide : 1<4) X).le
  have hsq : sqrt X ≤ 2*(2:ℝ)^n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hh : (X:ℝ) ≤ ((2:ℝ)^(n+1))^2 := by exact_mod_cast hi
    simpa [pow_succ,mul_comm] using hh
  have hlog : 2*((n:ℝ)*log 2) ≤ log X := by
    have h := log_le_log (by positivity : 0<((2:ℝ)^n)^2) (show ((2:ℝ)^n)^2 ≤ X by exact_mod_cast lo)
    simpa only [log_pow,Nat.cast_ofNat] using h
  have hcard : ((row n (2^n)).card:ℝ) ≤ (primeValues X).card := by
    exact_mod_cast row_le_values (by omega : 1 ≤ n) lo
  have bound := mul_le_mul hcard hlog (show 0 ≤ 2*((n:ℝ)*log 2) by positivity) (Nat.cast_nonneg _)
  have hlow := hT n (by omega)
  linarith only [bound,hlow,mul_le_mul_of_nonneg_left hsq hc.le]

end ProthPrime.Counting

#print axioms ProthPrime.Counting.row_le_values
#print axioms ProthPrime.Counting.lower_transfer
