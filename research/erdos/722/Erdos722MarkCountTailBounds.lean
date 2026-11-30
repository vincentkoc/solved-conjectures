import Erdos722BernoulliMarkWeights

/-! Two-sided exponential tails for the number of marks. The lower tail
allows a fraction of the candidate coordinates to have already been lost. -/
namespace Erdos722.UnavoidableOverlap
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def chance (V : Finset X) (q : ℝ) (P : Finset X → Prop) := average V q fun S => if P S then 1 else 0

omit [DecidableEq X] in
theorem chance_mono {V : Finset X} {q : ℝ} (lo : 0≤q) (hi : q≤1) {P Q : Finset X → Prop}
    (inc : ∀ S⊆V,P S → Q S) : chance V q P≤chance V q Q := by
  apply average_mono lo hi
  intro S hs
  split_ifs with a b b <;> norm_num
  exact b (inc S hs a)

theorem exponential_count (V : Finset X) {q : ℝ} (lo : 0≤q) (hi : q≤1) (θ : ℝ) :
    average V q (fun S => Real.exp (θ*S.card))≤Real.exp (q*(Real.exp θ-1)*V.card) := by
  have h : (fun S : Finset X => Real.exp (θ*S.card))=(fun S => Real.exp θ^S.card) := by
    ext S
    rw [mul_comm,Real.exp_nat_mul]
  rw [h,count_transform,mul_comm (q*_ : ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo (Real.exp_pos _).le)) _
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only

theorem lower_mark_tail (V : Finset X) {q t : ℝ} (lo : 0≤q) (hi : q≤1) (ht : 0≤t) (a : ℝ) :
    chance V q (fun P => (P.card:ℝ)≤a)≤Real.exp (t*a+q*(Real.exp (-t)-1)*V.card) := by
  have bound (P : Finset X) : (if (P.card:ℝ)≤a then (1:ℝ) else 0)≤Real.exp (t*a)*Real.exp (-t*P.card) := by
    rw [←Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_left h ht]
    · positivity
  apply (average_mono lo hi (fun P _ => bound P)).trans
  rw [average_scale,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exponential_count V lo hi (-t)) (Real.exp_pos _).le

theorem upper_mark_tail (V : Finset X) {q t : ℝ} (lo : 0≤q) (hi : q≤1) (ht : 0≤t) (a : ℝ) :
    chance V q (fun P => a≤(P.card:ℝ))≤Real.exp (-t*a+q*(Real.exp t-1)*V.card) := by
  have bound (P : Finset X) : (if a≤(P.card:ℝ) then (1:ℝ) else 0)≤Real.exp (-t*a)*Real.exp (t*P.card) := by
    rw [←Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp_iff.mpr
      nlinarith [mul_le_mul_of_nonneg_left h ht]
    · positivity
  apply (average_mono lo hi (fun P _ => bound P)).trans
  rw [average_scale,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exponential_count V lo hi t) (Real.exp_pos _).le

theorem exp_upper_small {t : ℝ} (lo : 0≤t) (small : t≤1/2) : Real.exp t-1≤t+2*t^2 := by
  have h := Real.exp_bound_div_one_sub_of_interval lo (by linarith)
  have d : 0<1-t := by linarith
  apply sub_le_iff_le_add.mpr
  apply h.trans
  apply (div_le_iff₀ d).mpr
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]

theorem exp_lower_small {t : ℝ} (lo : 0≤t) : Real.exp (-t)-1≤ -t+t^2 := by
  have d : 0<1+t := by linarith
  have h : 1+t≤Real.exp t := by simpa only [add_comm] using Real.add_one_le_exp t
  rw [Real.exp_neg,inv_eq_one_div]
  apply sub_le_iff_le_add.mpr
  apply (one_div_le_one_div_of_le d h).trans
  apply (div_le_iff₀ d).mpr
  nlinarith [mul_nonneg (sq_nonneg t) lo]

#print axioms chance_mono
#print axioms exponential_count
#print axioms lower_mark_tail
#print axioms upper_mark_tail
#print axioms exp_upper_small
#print axioms exp_lower_small
end
end Erdos722.UnavoidableOverlap
