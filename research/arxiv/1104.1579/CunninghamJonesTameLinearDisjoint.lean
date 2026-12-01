import CunninghamJonesTameIntersectionFields
import Mathlib.FieldTheory.LinearDisjoint

/-! The dyadic Jones fields at exponents h,k are linearly disjoint
precisely when h and k are relatively prime. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open IntermediateField Module
noncomputable section

theorem radical_one : radicalClosure 1=⊥ := by
  apply IntermediateField.finrank_eq_one_iff.mp
  exact mersenne_splitting_degree (h:=1) (by decide)

theorem jones_bot_iff {h : ℕ} (hp : 0<h) : jonesClosure h=⊥ ↔ h=1 := by
  constructor
  · intro eq
    have dim := jones_degree hp
    rw [eq,IntermediateField.finrank_bot] at dim
    have dv : h∣1 := dim ▸ dvd_mul_right h _
    exact Nat.dvd_one.mp dv
  · rintro rfl
    exact radical_one

theorem jones_linear_disjoint {h k : ℕ} (hp : 0<h) (kp : 0<k) :
    (jonesClosure h).LinearDisjoint (jonesClosure k) ↔ h.Coprime k := by
  constructor
  · intro hd
    have e := hd.inf_eq_bot
    rw [jones_intersection hp kp,jones_bot_iff (Nat.gcd_pos_of_pos_left k hp)] at e
    exact e
  · intro cop
    let : FiniteDimensional ℚ_[2] (jonesClosure h) := FiniteDimensional.of_finrank_pos
      ((jones_degree hp).symm ▸ Nat.mul_pos hp (conductor_pos hp))
    let : FiniteDimensional ℚ_[2] (jonesClosure k) := FiniteDimensional.of_finrank_pos
      ((jones_degree kp).symm ▸ Nat.mul_pos kp (conductor_pos kp))
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    have prod := gcd_degree_product hp kp
    rw [cop.gcd_eq_one,jones_degree (by decide : 0<1)] at prod
    simpa only [show 1*tameConductor 1=1 by decide,one_mul] using prod

#print axioms radical_one
#print axioms jones_linear_disjoint
end
end CunninghamChain.JonesFactorCounting.TameFields
