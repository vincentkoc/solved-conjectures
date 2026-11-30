import Green51MultiplicityWordCounts
import Green51EmpiricalWordMass

/-! # The entropy tilt and exact scaled factorial prefactor -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical
variable {d b : ℕ} (m : Fin (d+1) → ℕ)

theorem empirical_cost (bp : 0<b) (total : (∑ j,m j)=b) :
    b*poisson_cost (range (d+1)) (proportions m b)=
      b+∑ j,(m j:ℝ)*log (((m j:ℝ)/b)*(j.val.factorial:ℝ)) := by
  have bc : (0:ℝ)<b := by exact_mod_cast bp
  have mass : (∑ j,(m j:ℝ))=b := by exact_mod_cast total
  unfold poisson_cost
  rw [←Fin.sum_univ_eq_sum_range,mul_sum,←mass,←sum_add_distrib]
  rw [mass]
  apply sum_congr rfl
  intro j hj
  rw [proportion_apply,←mul_assoc,show (b:ℝ)*((m j:ℝ)/b)=m j by field_simp]
  by_cases z : m j=0
  · simp [z]
  · have mx : (0:ℝ)< m j := by exact_mod_cast Nat.pos_of_ne_zero z
    have fx : (0:ℝ)<j.val.factorial := by exact_mod_cast Nat.factorial_pos _
    rw [poisson_atom,log_div (div_pos mx bc).ne' (div_pos (exp_pos _) fx).ne',
      log_div (exp_pos _).ne' fx.ne',log_exp,log_mul (div_pos mx bc).ne' fx.ne']
    ring

theorem empirical_exp (bp : 0<b) (total : (∑ j,m j)=b) :
    exp (b*poisson_cost (range (d+1)) (proportions m b))=
      exp b*((∏ j,((m j:ℝ)/b)^m j)*(factorial_product m:ℝ)) := by
  rw [empirical_cost m bp total,exp_add,exp_sum]
  congr 1
  unfold factorial_product
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [exp_nat_mul]
  by_cases z : m j=0
  · simp [z]
  · have mx : (0:ℝ)< m j := by exact_mod_cast Nat.pos_of_ne_zero z
    rw [exp_log (by positivity),mul_pow]

theorem rate_prefactor (bp : 0<b) (total : (∑ j,m j)=b) :
    draw_rate m b*exp (b*poisson_cost (range (d+1)) (proportions m b))*
      (∏ j,scaled_hit (m j))=(scaled_hit b)^2 := by
  have pos : 0<factorial_product m := Finset.prod_pos (fun _ _ => pow_pos (Nat.factorial_pos _) _)
  have fp : (factorial_product m:ℝ)≠0 := by positivity
  have id := scaled_identity m bp total
  unfold word_mass at id
  rw [draw_rate,empirical_exp m bp total]
  calc
    _ = scaled_hit b*((Nat.multinomial univ m:ℝ)*(∏ j,((m j:ℝ)/b)^m j)*∏ j,scaled_hit (m j)) := by
      unfold scaled_hit;field_simp
    _ = _ := by rw [id];ring

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.empirical_cost
#print axioms Green51TypedCoordinateMenus.empirical_exp
#print axioms Green51TypedCoordinateMenus.rate_prefactor
