import Erdos33ArcsineSteps

/-! Uniform upper quadrature on each root progression and lower
quadrature on the target progression. -/

open Finset Real Erdos33ArcsineSteps

namespace Erdos33ResidueProgressionBounds

theorem radial_prefix {Y u q : ℝ} (hu : 0 ≤ u) (hq : 0<q) (J : ℕ)
    (inside : (u+q*J)^2<Y) :
    q*(∑ j∈range J,mass Y (u+q*j)) ≤ angle Y (u+q*J)-angle Y u := by
  induction J with
  | zero => simp
  | succ J ih =>
    have xp : 0 ≤ u+q*J := by positivity
    have xy : u+q*J ≤ u+q*(J+1:ℕ) := by push_cast;linarith
    have mid := (pow_le_pow_left₀ xp xy 2).trans_lt inside
    have step := radial_step xp xy inside
    rw [sum_range_succ,mul_add]
    push_cast at step ⊢
    nlinarith only [ih mid,step]

theorem progression_upper {Y u q t : ℝ} (hu : 0 ≤ u) (hq : 0<q) (ht : 0<t) (J : ℕ)
    (inside : (u+q*J)^2+t^2 ≤ Y) :
    (∑ j∈range (J+1),mass Y (u+q*j)) ≤ π/(2*q)+1/t := by
  have strict : (u+q*J)^2<Y := by nlinarith only [inside,sq_pos_of_pos ht]
  have cap := radial_prefix hu hq J strict
  have neg : 0 ≤ angle Y u := arcsin_nonneg.mpr (div_nonneg hu (sqrt_nonneg _))
  have pos := arcsin_le_pi_div_two ((u+q*J)/sqrt Y)
  change angle Y (u+q*J) ≤ π/2 at pos
  have first : (∑ j∈range J,mass Y (u+q*j)) ≤ π/(2*q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have rt : t ≤ sqrt (Y-(u+q*J)^2) := by
    have := sqrt_nonneg (Y-(u+q*J)^2)
    nlinarith only [inside,this,sq_sqrt (sub_nonneg.mpr strict.le),ht.le]
  rw [sum_range_succ]
  exact add_le_add first (one_div_le_one_div_of_le ht rt)

theorem target_prefix {Y q : ℝ} (hq : 0<q) (J : ℕ) (inside : q*J<Y) :
    2*(sqrt Y-sqrt (Y-q*J)) ≤ q*∑ j∈range J,target Y (q*(j+1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have xy : q*J ≤ q*(J+1:ℕ) := by push_cast;linarith
    have first := ih (xy.trans_lt inside)
    have step := target_step xy inside
    rw [sum_range_succ,mul_add]
    push_cast at step ⊢
    nlinarith only [first,step]

theorem target_mono {Y x y : ℝ} (le : x ≤ y) (h : y<Y) : target Y x ≤ target Y y :=
  one_div_le_one_div_of_le (sqrt_pos.2 (sub_pos.mpr h)) (sqrt_le_sqrt (by linarith))

end Erdos33ResidueProgressionBounds
