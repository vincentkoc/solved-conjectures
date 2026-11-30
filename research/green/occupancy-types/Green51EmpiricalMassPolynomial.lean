import Green51EmpiricalWordMass

/-! # A polynomial lower bound using only occupied multiplicity classes -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical
variable {J : Type*} [Fintype J] [DecidableEq J]

def occupied (m : J → ℕ) := univ.filter fun j => m j≠0

noncomputable def factor_bound (b : ℕ) := (1+2*|Stirling.stirlingSeq 1|)*((b:ℝ)+1)

theorem scaled_hit_bounds (k : ℕ) : 1≤ scaled_hit k ∧ scaled_hit k≤factor_bound k := by
  have sp := abs_nonneg (Stirling.stirlingSeq 1)
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · simp [scaled_hit,hit_rate,factor_bound,sp]
  have kc : (1:ℝ)≤k := by exact_mod_cast kp
  have lk := (show 1≤ sqrt π from Real.one_le_sqrt.mpr (le_trans (by norm_num) pi_gt_three.le)).trans (Stirling.sqrt_pi_le_stirlingSeq kp.ne')
  have sk : 1≤ sqrt (2*(k:ℝ)) := Real.one_le_sqrt.mpr (by linarith)
  have uk := (stirling_upper kp).trans (le_abs_self _)
  have root := sq_sqrt (show 0≤2*(k:ℝ) by positivity)
  have upper : sqrt (2*(k:ℝ))≤2*((k:ℝ)+1) := by nlinarith [sq_nonneg (sqrt (2*(k:ℝ))-1)]
  rw [scaled_hit,hit_stirling kp,exp_neg,mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
  constructor
  · simpa using mul_le_mul lk sk (by norm_num) (by linarith)
  · have scaled := mul_le_mul uk upper (sqrt_nonneg _) sp
    unfold factor_bound
    nlinarith only [scaled,kc]

theorem word_mass_floor (m : J → ℕ) {b : ℕ} (bp : 0<b) (total : (∑ j,m j)=b) :
    1≤word_mass m b*(factor_bound b)^(occupied m).card := by
  have mass : 0≤word_mass m b := by unfold word_mass;positivity
  have bound (j : J) : scaled_hit (m j)≤factor_bound b := by
    apply (scaled_hit_bounds _).2.trans
    have mb : (m j:ℝ)≤b := by exact_mod_cast (total ▸ single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ j))
    unfold factor_bound
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have tr : (∏ j:J,scaled_hit (m j))=∏ j∈occupied m,scaled_hit (m j) := by
    symm;apply prod_subset (subset_univ _)
    intro j _ miss
    have zero : m j=0 := by simpa [occupied] using miss
    simp [scaled_hit,hit_rate,zero]
  have ub : (∏ j:J,scaled_hit (m j))≤(factor_bound b)^(occupied m).card := by
    rw [tr,←prod_const]
    exact prod_le_prod (fun j _ => (zero_le_one.trans (scaled_hit_bounds _).1)) (fun j _ => bound j)
  exact (scaled_hit_bounds b).1.trans ((scaled_identity m bp total) ▸ mul_le_mul_of_nonneg_left ub mass)

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.occupied
#print axioms Green51OccupancyTypes.factor_bound
#print axioms Green51OccupancyTypes.scaled_hit_bounds
#print axioms Green51OccupancyTypes.word_mass_floor
