import Green22ValuationBands
import Green22PhaseColours

/-! # Effective separation inside a multiplicative interval -/

open Green22IntegerLogSpacing Green22QuantitativeCharacters Green22DirichletShifts
open Green22ValuationBands Green22PhaseColours

namespace Green22BlockSeparation

theorem valuation_time (M : ℕ) (α : ℝ) : ∃ t ∈ Set.Icc 0 (height M),
    ∀ y, 0 < y → y ≤ M → ‖wave (t*Real.log y)-wave (α*v y)‖ < 1/32 := by
  let c (n : ℕ) := wave (-(α*v n))
  have hmul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : c (a*b) = c a*c b := by
    simp [c,v_mul ha hb,mul_add,wave_add,mul_comm]
  obtain ⟨t,ht,hgood⟩ := exists_multiplier_time M c (fun n _ => norm_wave _) hmul
  refine ⟨t,ht,fun y hy hyM => ?_⟩
  specialize hgood y hy hyM
  rw [norm_wave_difference]
  simpa only [multiplier,c,phase_eq,← wave_add, sub_eq_neg_add] using hgood

theorem small_input {x y X B : ℕ} (hx : 0 < x) (hyx : y ≤ x) (hs : X ≤ x+y)
    (hp : x*y < B*X) : y ≤ 2*B := by
  have he : X ≤ 2*x := by omega
  have := Nat.mul_le_mul_left B he
  by_contra! hh
  nlinarith [Nat.mul_lt_mul_of_pos_left hh hx]

theorem log_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x*y)-Real.log (x+y)-Real.log y| ≤ y/x := by
  have hh : 0 < 1+y/x := by positivity
  have hsum : x+y=x*(1+y/x) := by field_simp
  rw [hsum,Real.log_mul hx.ne' hy.ne',Real.log_mul hx.ne' hh.ne']
  have he : Real.log x + Real.log y - (Real.log x + Real.log (1+y/x)) - Real.log y =
      - Real.log (1+y/x) := by ring
  rw [he,abs_neg,abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg hy.le hx.le]))]
  linarith [Real.log_le_sub_one_of_pos hh]

theorem displacement {x y X B : ℕ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x)
    (hs : X ≤ x+y) (hp : x*y < B*X) (hX : 256*(B:ℝ)*height (2*B) ≤ X)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (height (2*B))) :
    ‖wave (t*Real.log (x*y:ℕ)-t*Real.log (x+y:ℕ)) - wave (t*Real.log y)‖ ≤ 1/16 := by
  have hyB : (y:ℝ) ≤ 2*B := by exact_mod_cast small_input hx hyx hs hp
  have hxX : (X:ℝ) ≤ 2*x := by exact_mod_cast (show X ≤ 2*x by omega)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have hbt := mul_le_mul_of_nonneg_right ht.2 (show (0:ℝ) ≤ 2*B by positivity)
  have hty := mul_le_mul_of_nonneg_left hyB ht.1
  have hsmall : t*((y:ℝ)/x) ≤ 1/32 := by
    rw [←mul_div_assoc,div_le_iff₀ hx']
    nlinarith only [hxX,hX,hbt,hty]
  have herr := mul_le_mul_of_nonneg_left (log_error hx' hy') ht.1
  rw [norm_wave_difference, Nat.cast_mul, Nat.cast_add]
  rw [show t*Real.log ((x:ℝ)*y) - t*Real.log ((x:ℝ)+y) - t*Real.log y =
      t*(Real.log ((x:ℝ)*y) - Real.log ((x:ℝ)+y) - Real.log y) by ring]
  have hh := herr.trans hsmall
  rw [← abs_of_nonneg ht.1, ← abs_mul] at hh
  exact (wave_small (by linarith : |t * _| ≤ 1)).trans (by linarith)

theorem band_angle {d a : ℕ} (ha : 0 < a) (hl : a ≤ 2*d) (hu : 2*d < 2*a) :
    (4/3:ℝ) ≤ ‖wave ((4*Real.pi/(3*a))*d)-1‖ := by
  have ha' : 0 < (3:ℝ)*a := by positivity
  have hl' : (a:ℝ) ≤ 2*d := by exact_mod_cast hl
  have hu' : 2*(d:ℝ) < 2*a := by exact_mod_cast hu
  apply wave_far
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha']
    nlinarith [mul_le_mul_of_nonneg_left hl' Real.pi_pos.le, mul_pos Real.pi_pos (show (0:ℝ) < a by positivity)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ ha']
    nlinarith [mul_lt_mul_of_pos_left hu' Real.pi_pos, mul_pos Real.pi_pos (show (0:ℝ) < a by positivity)]

#print axioms valuation_time
#print axioms displacement
#print axioms band_angle
end Green22BlockSeparation
