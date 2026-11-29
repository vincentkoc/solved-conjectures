import Erdos722CarrierSupportedOverlap
import Erdos722QuadraticTowerCounts
import Mathlib.Data.Nat.Choose.Bounds

/-! # A strict lower bound on intersection in any large quadratic carrier-supported family -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem twice_over_square_le_critical {q : ℕ} (hq : 6≤q) :
    2/(q:ℝ)^2≤1/(((q-2).choose 2:ℕ):ℝ) := by
  have cpos : 0<(q-2).choose 2 := Nat.choose_pos (by omega)
  have qr : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have den := Nat.descFactorial_eq_factorial_mul_choose (q-2) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at den
  have prod := Nat.mul_le_mul (Nat.sub_le (q-2) 1 |>.trans (Nat.sub_le q 2)) (Nat.sub_le q 2)
  apply (div_le_div_iff₀ (sq_pos_of_pos qr) (by exact_mod_cast cpos)).mpr
  rw [one_mul]
  exact_mod_cast (show 2*(q-2).choose 2≤q^2 by nlinarith only [den,prod])

theorem quadratic_critical_witness {q : ℕ} (hq : 6≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1))
    (F : Finset (Finset (Finset (Fin (q^2+1)))))
    (supported : ∀ H∈F,H.IsBlockDesign 3 5 ∧ H⊆M.pool)
    (large : 2*(q*(q^2+1))*(q+1).choose 5<F.card) :
    ∃ H∈F,∃ K∈F,H≠K ∧ (1/(((q-2).choose 2:ℕ):ℝ))*H.card<((H∩K).card:ℝ) := by
  let D := (q-2).choose 2
  have den : 2≤D := (by decide : 2≤(3:ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
  have dr : (2:ℝ)≤D := by exact_mod_cast den
  have frac : M.fraction=1/(D:ℝ) := by
    rw [M.fraction_eq (by omega),threshold,show q+1-3=q-2 by omega]
  have half : M.fraction≤1/2 := by rw [frac];exact one_div_le_one_div_of_le (by norm_num) dr
  have count := quadratic_master_count (by omega : 4≤q) M
  have master : 0<M.master.card := by rw [count];positivity
  by_contra! cap
  have b := M.supported_critical F (by omega) master (by linarith : M.fraction<1) supported
    (fun H h K k ne => by rw [frac];exact cap H h K k ne)
  rw [M.pool_card,count] at b
  have fee := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-M.fraction by linarith) (Nat.cast_nonneg F.card)
  have big : (2*(q*(q^2+1))*(q+1).choose 5:ℕ)<(F.card:ℝ) := by exact_mod_cast large
  push_cast at b big
  linarith only [b,fee,big]

theorem quadratic_size_above_pool {q d a : ℕ} (hq : 2≤q) (hd : 1≤d) (ha : 1≤a) :
    2*(q*(q^2+1))*(q+1).choose 5<2^(16*a*d*q^2) := by
  let B := 2^(q^2)
  have top : q^2+1≤B := Nat.lt_two_pow_self
  have sq : q≤q^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (by decide : 1≤2)
  have base : q+1≤B := by omega
  have five := (Nat.choose_le_pow (q+1) 5).trans (Nat.pow_le_pow_left base 5)
  have dp : 1≤a*d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have pay : q^2≤(a*d)*q^2 := by simpa only [one_mul] using Nat.mul_le_mul_right (q^2) dp
  calc
    _ ≤ 2*(B*B)*B^5 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) top)) five
    _ = 2^(1+7*q^2) := by
      dsimp only [B];rw [pow_add,Nat.mul_comm 7 (q^2),pow_mul];ring
    _ < _ := Nat.pow_lt_pow_right (by decide : 1<2) (by nlinarith only [pay,sq,hq])

#print axioms twice_over_square_le_critical
#print axioms quadratic_critical_witness
#print axioms quadratic_size_above_pool
end
end Erdos722.BlockRefinements
