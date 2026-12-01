import Mathlib

/-! # Uniform anti-concentration of sums of fair signs -/

open Nat

namespace Green91FairMarginAtoms

theorem central_square (m : ℕ) :
    (m+1) * (Nat.centralBinom m)^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ratio : (m+2)*(2*(2*m+1))^2 ≤ 16*(m+1)^3 := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = (m+2)*((m+1)*Nat.centralBinom (m+1))^2 := by ring
      _ = (m+2)*(2*(2*m+1))^2*(Nat.centralBinom m)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 16*(m+1)^3*(Nat.centralBinom m)^2 := Nat.mul_le_mul_right _ ratio
      _ = (m+1)^2*(16*((m+1)*(Nat.centralBinom m)^2)) := by ring
      _ ≤ (m+1)^2*16^(m+1) := by
        rw [pow_succ (16:ℕ) m, Nat.mul_comm (16^m) 16]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)

theorem odd_atom (m i : ℕ) : (2*m+1).choose i ≤ 2*Nat.centralBinom m := by
  cases i with
  | zero =>
    rw [Nat.choose_zero_right]
    have h := Nat.centralBinom_pos m
    omega
  | succ i =>
    rw [Nat.choose_succ_succ]
    have h₀ := Nat.choose_le_centralBinom i m
    have h₁ := Nat.choose_le_centralBinom i.succ m
    omega

theorem row_square (k i : ℕ) : (k+1)*(k.choose i)^2 ≤ 2*4^k := by
  let m := k/2
  have hm : k = 2*m ∨ k = 2*m+1 := by dsimp [m]; omega
  have hc := central_square m
  have hp : (4:ℕ)^(2*m) = 16^m := by rw [pow_mul]; norm_num
  rcases hm with h|h
  · rw [h,hp]
    have ha := Nat.choose_le_centralBinom i m
    calc
      _ ≤ (2*m+1)*(Nat.centralBinom m)^2 := by gcongr
      _ ≤ 2*((m+1)*(Nat.centralBinom m)^2) := by
        rw [← Nat.mul_assoc]
        gcongr
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  · rw [h,pow_succ (4:ℕ) (2*m),hp]
    have ha := odd_atom m i
    calc
      _ ≤ (2*m+1+1)*(2*Nat.centralBinom m)^2 := by gcongr
      _ = 8*((m+1)*(Nat.centralBinom m)^2) := by ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left 8 hc]

theorem atom_bound (k i : ℕ) :
    ((k.choose i : ℕ) : ℝ) / 2^k ≤ Real.sqrt (2/(k+1 : ℝ)) := by
  have hi : (((k:ℝ)+1)*((k.choose i:ℕ):ℝ)^2) ≤ 2*(4:ℝ)^k := by
    exact_mod_cast row_square k i
  have hk : 0<(k:ℝ)+1 := by positivity
  have h2 : 0<(2:ℝ)^k := by positivity
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos h2) hk]
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num
  linarith

#print axioms atom_bound
end Green91FairMarginAtoms
