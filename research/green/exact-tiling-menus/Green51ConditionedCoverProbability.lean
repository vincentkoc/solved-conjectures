import Green51FiniteTilingMenus
import Green51DistinctDrawFactors
import Green51PermutationHitRate

/-! # The exact conditioning factor and a uniform bound for menus -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

noncomputable def success_fraction (D : Finset (Finset G)) (b : ℕ) : ℝ :=
  ((covers D b).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem conditioned_fraction (D : Finset (Finset G)) {b : ℕ} (room : b≤Fintype.card G) :
    distinct_draw (Fintype.card G) b*success_fraction D b=
    ((covers D b).card:ℝ)*b.factorial/(Fintype.card G:ℝ)^b := by
  have pos : (0:ℝ)<(Fintype.card G).choose b := by exact_mod_cast Nat.choose_pos room
  unfold distinct_draw success_fraction
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp <;> ring

theorem uniform_estimate (D : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (order : Fintype.card G=b*a) (shape : ∀ A∈D,A.card=a) :
    distinct_draw (Fintype.card G) b*success_fraction D b≤D.card*hit_rate b := by
  have room : b≤Fintype.card G := order ▸ Nat.le_mul_of_pos_right b ap
  rw [conditioned_fraction D room,order]
  have cb : ((covers D b).card:ℝ)≤D.card*(a:ℝ)^b := by exact_mod_cast cover_count D ap order shape
  have npos : 0<((b*a:ℕ):ℝ)^b := by positivity
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cb (by positivity)) npos.le).trans_eq
  unfold hit_rate
  push_cast
  rw [mul_pow]
  field_simp

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.success_fraction
#print axioms Green51ExactTilingMenus.conditioned_fraction
#print axioms Green51ExactTilingMenus.uniform_estimate
