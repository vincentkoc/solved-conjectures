import ProthDyadicTotal

/-! # Upper counting order for the canonical set of Proth primes -/

open Finset Real Filter Asymptotics
open scoped Topology
namespace ProthPrime.Counting

theorem value_bound {X : ℕ} (hx : 4^32 ≤ X) :
    ((primeValues X).card:ℝ)*log X ≤ 9728*sqrt X := by
  classical
  let j := Nat.log 4 X
  have x0 : 0 < X := by omega
  have jt : 32 ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have lo : (2^j)^2 ≤ X := by
    simpa only [pow_right_comm (2:ℕ) j 2] using
      (show (2^2:ℕ)^j ≤ X from Nat.pow_log_le_self 4 x0.ne')
  have hi : X ≤ (2^(j+1))^2 := by
    rw [pow_right_comm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<4) X).le
  have hs : primeValues X ⊆ primeValues ((2^(j+1))^2) := by
    intro p hp
    obtain ⟨hp,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hp) (by omega)),pr⟩
  let V := ((primeValues ((2^(j+1))^2)).card:ℝ)
  have hc : ((primeValues X).card:ℝ) ≤ V := by dsimp [V];exact_mod_cast card_le_card hs
  have lx : log (X:ℝ) ≤ 2*((j+1:ℝ)*log 2) := by
    have h := log_le_log (by exact_mod_cast x0 : 0<(X:ℝ))
      (show (X:ℝ) ≤ ((2:ℝ)^(j+1))^2 by exact_mod_cast hi)
    simpa only [log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using h
  have hsqrt : (2:ℝ)^j ≤ sqrt X := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast lo
  have hdy := dyadic_total (t:=j+1) (by omega)
  change V*(((j+1:ℕ):ℝ)*log 2) ≤ _ at hdy
  rw [Nat.cast_add_one,pow_succ] at hdy
  have hmul := mul_le_mul hc lx (log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) (show 0≤V by dsimp [V];positivity)
  linarith only [hdy,hmul,hsqrt]

theorem prime_count_isBigO :
    (fun x : ℝ => ((primeValues ⌊x⌋₊).card:ℝ)) =O[atTop] (fun x => sqrt x / log x) := by
  rw [isBigO_iff]
  refine ⟨19456,?_⟩
  filter_upwards [eventually_ge_atTop ((4:ℝ)^32+2)] with x hx
  let N := ⌊x⌋₊
  have nx : 4^32 ≤ N := Nat.le_floor (by exact_mod_cast (show (4:ℝ)^32 ≤ x by linarith))
  have hn : 2 ≤ N := by omega
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have nx' : (N:ℝ) ≤ x := Nat.floor_le (by linarith [show (0:ℝ) ≤ 4^32 by positivity])
  have xpos : 1 < x := by norm_num at hx;linarith
  have nr : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hh : x ≤ (N:ℝ)^2 := by nlinarith only [Nat.lt_floor_add_one x,nr,mul_nonneg (by linarith : 0 ≤ (N:ℝ)-2) npos.le]
  have lg := log_le_log (by linarith : 0<x) hh
  rw [log_pow] at lg
  have hcount := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (primeValues N).card (α:=ℝ))
  have h := value_bound nx
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (primeValues ⌊x⌋₊).card (α:=ℝ)),abs_of_nonneg (div_nonneg (sqrt_nonneg x) (log_nonneg xpos.le))]
  rw [← mul_div_assoc,le_div_iff₀ (log_pos xpos)]
  change ((primeValues N).card:ℝ)*log x ≤ 19456*sqrt x
  calc _ ≤ ((primeValues N).card:ℝ)*((2:ℝ)*log N) := by exact_mod_cast hcount
       _ = 2*(((primeValues N).card:ℝ)*log N) := by ring
       _ ≤ 2*(9728*sqrt N) := mul_le_mul_of_nonneg_left h (by norm_num)
       _ ≤ _ := by linarith only [Real.sqrt_le_sqrt nx']

end ProthPrime.Counting

#print axioms ProthPrime.Counting.value_bound
#print axioms ProthPrime.Counting.prime_count_isBigO
