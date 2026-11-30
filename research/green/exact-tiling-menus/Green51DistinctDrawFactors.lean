import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # The cost of conditioning on distinct labels -/

open scoped Pointwise

open Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical

noncomputable def distinct_draw (N b : ℕ) : ℝ := (N.descFactorial b:ℝ)/(N:ℝ)^b

theorem draw_upper {N : ℕ} (hp : 0<N) (b : ℕ) : distinct_draw N b≤1 := by
  unfold distinct_draw
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.descFactorial_le_pow N b

theorem power_lower {N b : ℕ} (hp : 0<N) (room : b≤N) :
    (1-(b:ℝ)/N)^b≤distinct_draw N b := by
  have nat : (N-b)^b≤N.descFactorial b :=
    (Nat.pow_le_pow_left (by omega : N-b≤N+1-b) b).trans (Nat.pow_sub_le_descFactorial N b)
  have bn : ((N-b:ℕ):ℝ)=(N:ℝ)-b := Nat.cast_sub room
  have base : 1-(b:ℝ)/N=((N-b:ℕ):ℝ)/N := by rw [bn];field_simp
  rw [base,div_pow,distinct_draw]
  exact div_le_div_of_nonneg_right (by exact_mod_cast nat) (by positivity)

theorem birthday_lower {N b : ℕ} (hp : 0<N) (room : b≤N) :
    1-(b:ℝ)^2/N≤distinct_draw N b := by
  have p : (0:ℝ)<N := by positivity
  have le : (b:ℝ)/N≤1 := (div_le_one p).mpr (by exact_mod_cast room)
  have bern := one_add_mul_le_pow (show (-2:ℝ)≤ -((b:ℝ)/N) by linarith) b
  have low := power_lower hp room
  rw [sub_eq_add_neg] at low
  calc 1-(b:ℝ)^2/N = 1+(b:ℝ)*-((b:ℝ)/N) := by ring
       _ ≤ _ := bern.trans low

theorem correction_bound {a b : ℕ} (ap : 1<a) (bp : 0<b) :
    0<distinct_draw (b*a) b ∧ log (1-1/(a:ℝ))≤log (distinct_draw (b*a) b)/(b:ℝ) := by
  have pos : 0<b*a := Nat.mul_pos bp (by omega)
  have room : b≤b*a := Nat.le_mul_of_pos_right _ (by omega)
  have h := power_lower pos room
  have same : (b:ℝ)/(b*a:ℕ)=1/(a:ℝ) := by push_cast;field_simp
  rw [same] at h
  have small : 0<1-1/(a:ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast ap)
  have pd := (pow_pos small _).trans_le h
  refine ⟨pd,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have logh := log_le_log (pow_pos small _) h
  rwa [log_pow,mul_comm] at logh

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.distinct_draw
#print axioms Green51ExactTilingMenus.draw_upper
#print axioms Green51ExactTilingMenus.power_lower
#print axioms Green51ExactTilingMenus.birthday_lower
#print axioms Green51ExactTilingMenus.correction_bound
