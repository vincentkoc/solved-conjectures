import Green51OmissionMomentScales
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Independent marks on a finite set and their local probabilities -/

open scoped Pointwise

open Filter Finset Real
open scoped Topology
namespace Green51BalancedOmissions

def mark_mass (m b : ℕ) (p : ℝ) : ℝ := p^b*(1-p)^(m-b)

theorem mark_total {ι : Type*} (U : Finset ι) (p : ℝ) :
    ∑ S∈U.powerset,mark_mass U.card S.card p=1 := by
  simpa [mark_mass] using sum_pow_mul_eq_add_pow p (1-p) U

theorem mark_scaled_limit (b : ℕ) (lam : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^b*mark_mass m b (lam/m)) atTop (𝓝 (lam^b*exp (-lam))) := by
  have z := (tendsto_const_nhds (x:=lam)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have unit : Tendsto (fun m : ℕ => 1-lam/(m:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub z
  have bulk : Tendsto (fun m : ℕ => (1-lam/(m:ℝ))^m) atTop (𝓝 (exp (-lam))) := by
    simpa only [neg_div,←sub_eq_add_neg] using tendsto_one_add_div_pow_exp (-lam)
  have h := (bulk.div (unit.pow b) (by simp)).const_mul (lam^b)
  rw [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 0,unit.eventually_const_lt (by norm_num : (0:ℝ)<1)] with m hb hp hpositive
  have pos : (m:ℝ)≠0 := by exact_mod_cast hp.ne'
  have nz : (1-lam/(m:ℝ))^b≠0 := pow_ne_zero _ hpositive.ne'
  change lam^b*((1-lam/(m:ℝ))^m/(1-lam/(m:ℝ))^b)=_
  have split : (1-lam/(m:ℝ))^m=(1-lam/(m:ℝ))^(m-b)*(1-lam/(m:ℝ))^b := by
    rw [←pow_add,Nat.sub_add_cancel hb]
  rw [split,mul_div_cancel_right₀ _ nz]
  unfold mark_mass
  rw [←mul_assoc,←mul_pow,show (m:ℝ)*(lam/m)=lam by field_simp]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.mark_mass
#print axioms Green51BalancedOmissions.mark_total
#print axioms Green51BalancedOmissions.mark_scaled_limit
