import Mathlib

/-! A finite certificate for the weighted sieve at level eleven twentieths. -/
namespace CunninghamChain.ShortLevel
open Finset Real

def roundedCost (i : ℕ) : ℕ := 10^8 * (1370-i) / (i*(1538-i)) + 1

private theorem rounded_total :
    ∑ i ∈ Ico 400 1370, roundedCost i ≤ 88873000 := by
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 1000000 in
  decide +kernel

theorem weight_margin :
    (∑ i ∈ Ico (400:ℕ) 1370, ((1370:ℝ)-i)/(1538-i)*log (((i:ℝ)+1)/i)) <
      (1311:ℝ)*log (569/200)/1538 := by
  have term (i : ℕ) (mem : i ∈ Ico 400 1370) :
      ((1370:ℝ)-i)/(1538-i)*log (((i:ℝ)+1)/i) ≤ (roundedCost i:ℝ)/10^8 := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    have ip : (0:ℝ)< i := by exact_mod_cast (show 0< i by omega)
    have den : (0:ℝ)<1538-i := by
      have : (i:ℝ)<1370 := by exact_mod_cast hi
      linarith
    have top : (0:ℝ)≤1370-i := sub_nonneg.mpr (by exact_mod_cast hi.le)
    have lg := log_le_sub_one_of_pos (show 0<((i:ℝ)+1)/i by positivity)
    rw [show ((i:ℝ)+1)/i-1=1/i by field_simp; ring] at lg
    have d : 0 < i*(1538-i) := Nat.mul_pos (by omega) (by omega)
    have h : 10^8*(1370-i) < roundedCost i*(i*(1538-i)) :=
      (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _)
    have cast : (10:ℝ)^8*(1370-i) ≤ (roundedCost i:ℝ)*((i:ℝ)*(1538-i)) := by
      have lifted := (Nat.cast_le (α:=ℝ)).mpr h.le
      norm_num [Nat.cast_sub hi.le,Nat.cast_sub (show i≤1538 by omega)] at lifted ⊢
      exact lifted
    refine (mul_le_mul_of_nonneg_left lg (div_nonneg top den.le)).trans ?_
    field_simp [ip.ne',den.ne']
    nlinarith only [cast]
  have sum := sum_le_sum term
  rw [←sum_div,←Nat.cast_sum] at sum
  have upper : ((∑ i ∈ Ico 400 1370, roundedCost i : ℕ):ℝ) ≤ 88873000 := by
    exact_mod_cast rounded_total
  have lower := sum_range_le_log_div (x:=(369/769:ℝ)) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at lower
  linarith only [lower,upper,sum]

#print axioms weight_margin
end CunninghamChain.ShortLevel
