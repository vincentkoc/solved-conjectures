import SquareRootShiftFirstDifference
import SquareRootFixedPrecision

/-! Sign and separation for the original square-root comparison at a finite translate. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real RadicalSeparation

def translate (T : ℕ) (a : List ℕ) := a.map (T+·)

theorem rootSum_translate (T : ℕ) (hT : 0<T) (a : List ℕ) :
    rootSum (translate T a) = √(T:ℝ) * normalized a T := by
  induction a with
  | nil => simp [rootSum,translate,normalized]
  | cons x a ih =>
    change √((↑(T+x):ℝ))+rootSum (translate T a) =
      √(T:ℝ)*((1+(x:ℝ)/T)^(1/2:ℝ)+normalized a T)
    rw [ih,mul_add,← Real.sqrt_eq_rpow,← Real.sqrt_mul (Nat.cast_nonneg T)]
    congr 2
    push_cast
    field_simp

private theorem signed_margin {w v c : ℝ} (hc : 0<c) (hv : c≤|v|) (he : |w-v|≤c/2) :
    (0<w ↔ 0<v) ∧ c/2 ≤ |w| := by
  obtain ⟨lo,hi⟩ := abs_le.mp he
  rcases lt_or_ge 0 v with hp|hn
  · rw [abs_of_pos hp] at hv
    have pos : 0<w := by linarith
    exact ⟨iff_of_true pos hp, by rw [abs_of_pos pos]; linarith⟩
  · rw [abs_of_nonpos hn] at hv
    have neg : w<0 := by linarith
    exact ⟨iff_of_false neg.not_gt hn.not_gt, by rw [abs_of_neg neg]; linarith⟩

theorem translated_sign_gap {a b : List ℕ} {r H T : ℕ} (hT : 0<T)
    (width : ∀ m ∈ a++b, m ≤ H) (lower : ∀ j < r, moment a j = moment b j)
    (different : moment a r ≠ moment b r)
    (height : 2*(a.length+b.length)*H^(r+1) ≤ T) :
    (rootSum (translate T b)<rootSum (translate T a) ↔ 0 < lead a b r) ∧
    √(T:ℝ) * |coeff r| / 2 ≤ |rootSum (translate T a)-rootSum (translate T b)| * (T:ℝ)^r := by
  have pos : 0 < (T:ℝ) := by exact_mod_cast hT
  have pr := pow_pos pos r
  have sq := Real.sqrt_pos_of_pos pos
  let w := normalized a T-normalized b T
  have e := first_difference_error pos width lower (by exact_mod_cast height)
  change |w-lead a b r/(T:ℝ)^r| ≤ _ at e
  have scaled := mul_le_mul_of_nonneg_right e pr.le
  rw [← abs_of_pos pr, ← abs_mul] at scaled
  rw [abs_of_pos pr,sub_mul,div_mul_cancel₀ _ pr.ne'] at scaled
  have rhs : |coeff r|/(2*(T:ℝ)^r)*(T:ℝ)^r = |coeff r|/2 := by field_simp
  rw [rhs] at scaled
  have cpos : 0 < |coeff r| := (pow_pos (by norm_num : (0:ℝ)<1/4) r).trans_le (coeff_size r).1
  have cl : |coeff r| ≤ |lead a b r| := by
    rw [lead,abs_mul]
    exact le_mul_of_one_le_right cpos.le (integral_moment_gap different)
  obtain ⟨sg,margin⟩ := signed_margin cpos cl scaled
  rw [mul_pos_iff_of_pos_right pr] at sg
  rw [rootSum_translate T hT,rootSum_translate T hT,← mul_sub,
      abs_mul, abs_of_pos sq, mul_lt_mul_iff_right₀ sq]
  refine ⟨(sub_pos.symm.trans sg),?_⟩
  rw [abs_mul, abs_of_pos pr] at margin
  change √(T:ℝ)*|coeff r|/2 ≤ (√(T:ℝ)*|w|)*(T:ℝ)^r
  linarith only [mul_le_mul_of_nonneg_left margin sq.le]

#print axioms PolyTime.RadicalShift.rootSum_translate
#print axioms PolyTime.RadicalShift.translated_sign_gap

end PolyTime.RadicalShift
