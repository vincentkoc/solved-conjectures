import Erdos722TwoHoleClosures

/-! Completion at infinity recovers the additive subgroup of a normalized finite set. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem puncture_add {U : Finset (OnePoint K)} (hz : (↑(0:K):OnePoint K)∈U)
    (h : closedAt ∞ U) {x y : K} (hx : (x:OnePoint K)∈U) (hy : (y:OnePoint K)∈U) :
    (↑(x+y):OnePoint K)∈U := by
  by_cases h0 : x = 0
  · simpa [h0] using hy
  by_cases h1 : y = 0
  · simpa [h1] using hx
  by_cases he : x = y
  · simpa [he,CharTwo.add_self_eq_zero] using hz
  have hn : x+y ≠ 0 := fun e ↦ he (CharTwo.add_eq_zero.mp e)
  have hxt : x ≠ x+y := fun e ↦ h1 (add_left_cancel (a:=x) (by simpa using e.symm))
  have hyt : y ≠ x+y := fun e ↦ h0 (add_right_cancel (b:=y) (by simpa using e.symm))
  let B : Finset (OnePoint K) := {((0:K):OnePoint K),(x:OnePoint K),(y:OnePoint K),((x+y:K):OnePoint K)}
  let T : Finset (OnePoint K) := {((0:K):OnePoint K),(x:OnePoint K),(y:OnePoint K)}
  have zsum : x+(y+(x+y))=0 := by rw [←add_assoc,CharTwo.add_self_eq_zero]
  have hb : flat B := by simp [flat,B,Ne.symm h0,Ne.symm h1,hn.symm,he,hxt,hyt,coord,zsum]
  have ht : T.card=3 := by simp [T,Ne.symm h0,Ne.symm h1,he]
  have sub : T⊆B∩U := by
    apply Finset.subset_inter
    · simp [T,B,Finset.insert_subset_iff]
    · simp [T,Finset.insert_subset_iff,hz,hx,hy]
  exact h B ((centered_infty B).mpr hb) (ht ▸ card_le_card sub) (by simp [B])

/-- Affine coordinates of a subset closed at infinity and containing zero. -/
def affineGroup (U : Finset (OnePoint K)) (hz : (↑(0:K):OnePoint K)∈U) (h : closedAt ∞ U) :
    AddSubgroup K where
  carrier := {x : K | (x:OnePoint K)∈U}
  zero_mem' := hz
  add_mem' := puncture_add hz h
  neg_mem' := by intro x hx; simpa only [CharTwo.neg_eq] using hx

theorem affineGroup_finite (U : Finset (OnePoint K)) (hz : (↑(0:K):OnePoint K)∈U)
    (h : closedAt ∞ U) : Finite (affineGroup U hz h) := by
  apply Finite.of_injective (fun x : affineGroup U hz h ↦ (⟨↑(x:K),x.property⟩ : U))
  intro x y e
  exact Subtype.ext (coe_eq_coe.mp (congrArg Subtype.val e))

#print axioms puncture_add
#print axioms affineGroup_finite
end Erdos722.TwoPunctures
