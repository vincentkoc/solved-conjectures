import Erdos722OverlargeQuadrupleRigidity

/-! Intrinsic fourth-point closure of a subset of a binary projective line. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

/-- Every block of the punctured system meeting the subset in at least three
points is completely contained in the subset. -/
def closedAt (t : OnePoint K) (U : Finset (OnePoint K)) : Prop :=
  ∀ B, centered t B → 3≤(B∩U).card → B⊆U

/-- Membership on the standard projective line over an actual subfield. -/
def overField (S : Subfield K) : OnePoint K → Prop
  | ∞ => True
  | (a : K) => a∈S

/-- A projective image of a subfield line, expressed on the ambient point set. -/
def isSubfieldLine (U : Finset (OnePoint K)) : Prop :=
  ∃ (S : Subfield K) (g : GL (Fin 2) K), ∀ p : OnePoint K, g • p∈U ↔ overField S p

theorem move_cancel (g : GL (Fin 2) K) (B : Finset (OnePoint K)) : move g (move g⁻¹ B) = B := by
  rw [←move_mul,mul_inv_cancel,move_one]

private theorem push_closed {t : OnePoint K} {U : Finset (OnePoint K)} (h : closedAt t U)
    (g : GL (Fin 2) K) : closedAt (g • t) (move g U) := by
  intro B hb h3
  let C := move g⁻¹ B
  have eq : move g C = B := move_cancel g B
  rw [←eq,centered_move] at hb
  rw [←eq] at h3 ⊢
  have cut : move g C ∩ move g U = move g (C ∩ U) := by
    unfold move
    rw [Finset.map_inter]
  rw [cut,move,card_map] at h3
  exact map_subset_map.mpr (h C hb h3)

theorem closedAt_move (g : GL (Fin 2) K) (t : OnePoint K) (U : Finset (OnePoint K)) :
    closedAt (g • t) (move g U) ↔ closedAt t U := by
  refine ⟨fun h ↦ ?_,fun h ↦ push_closed h g⟩
  simpa only [←move_mul,inv_mul_cancel,move_one,inv_smul_smul] using push_closed h g⁻¹

theorem member_in_chart (g : GL (Fin 2) K) (U : Finset (OnePoint K)) (p : OnePoint K) :
    p∈move g⁻¹ U ↔ g • p∈U := by
  simpa only [inv_smul_smul] using (mem_move g⁻¹ U (g • p))

#print axioms closedAt_move
#print axioms member_in_chart
end Erdos722.TwoPunctures
