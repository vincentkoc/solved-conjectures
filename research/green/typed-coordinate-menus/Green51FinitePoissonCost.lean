import Green51LocalPoissonEntropy

/-! # Every finitely supported probability profile has positive Poisson cost -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical

theorem poisson_partial (d : ℕ) : (∑ j∈range d,poisson_atom j)<1 := by
  have sum := Real.sum_le_exp_of_nonneg (show 0≤(1:ℝ) by norm_num) (d+1)
  simp only [one_pow,sum_range_succ] at sum
  have strict : (∑ j∈range d,1/(j.factorial:ℝ))<exp 1 := by
    linarith only [sum,show 0<(1:ℝ)/(d.factorial:ℝ) by positivity]
  have product : exp (-1)*exp 1=1 := by rw [←exp_add];norm_num
  rw [←product]
  change (∑ j∈range d,exp (-1)/(j.factorial:ℝ))<_
  calc
    _ = exp (-1)*(∑ j∈range d,1/(j.factorial:ℝ)) := by rw [Finset.mul_sum];apply sum_congr rfl;intro j hj;ring
    _ < _ := mul_lt_mul_of_pos_left strict (exp_pos _)

theorem row_cost (x y : ℝ) (nx : 0≤x) (py : 0<y) : x-y≤x*log (x/y) := by
  rcases eq_or_lt_of_le nx with rfl|px
  · simp [py.le]
  have h := Real.log_le_sub_one_of_pos (div_pos py px)
  rw [Real.log_div py.ne' px.ne'] at h
  rw [Real.log_div px.ne' py.ne']
  have scaled := mul_le_mul_of_nonneg_left h px.le
  simp only [mul_sub,mul_one,show x*(y/x)=y by field_simp] at scaled
  linarith

theorem finite_cost_pos (d : ℕ) (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j) (total : (∑ j∈range d,μ j)=1) :
    0<poisson_cost (range d) μ := by
  have lo := sum_le_sum (s:=range d) (fun j _ => row_cost (μ j) (poisson_atom j) (nn j) (by unfold poisson_atom;positivity))
  rw [sum_sub_distrib,total] at lo
  exact (sub_pos.mpr (poisson_partial d)).trans_le lo

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.poisson_partial
#print axioms Green51TypedCoordinateMenus.row_cost
#print axioms Green51TypedCoordinateMenus.finite_cost_pos
