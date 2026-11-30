import Green51ScaledHoleCounts
import Green51TilingMenuRates

/-! # The fixed-size probability of almost tiling -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

theorem slice_identity (D : Finset (Finset G)) {b : ℕ} (fit : b≤Fintype.card G) (δ : ℝ) :
    distinct_draw (Fintype.card G) b*near_fraction D b δ=
    ((near_menu D b δ).card:ℝ)*b.factorial/(Fintype.card G:ℝ)^b := by
  have pos : (0:ℝ)<(Fintype.card G).choose b := by exact_mod_cast Nat.choose_pos fit
  unfold distinct_draw near_fraction
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp <;> ring

theorem probability_bound (D : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (bp : 0<b) (order : Fintype.card G=b*a)
    (shape : ∀ A∈D,A.card=a) (δ : ℝ) {t y : ℝ} (tp : 0<t) (yp : 0<y) (yu : y≤1) :
    distinct_draw (Fintype.card G) b*near_fraction D b δ≤D.card*hit_rate b*(near_factor t y δ)^b := by
  rw [slice_identity D (order ▸ Nat.le_mul_of_pos_right b ap) δ,order]
  have cap := finite_cost D ap order shape δ tp yp yu
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (by positivity)) (by positivity)).trans_eq
  unfold hit_rate
  push_cast
  rw [mul_pow]
  field_simp <;> ring

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.slice_identity
#print axioms Green51NearTilingMenus.probability_bound
