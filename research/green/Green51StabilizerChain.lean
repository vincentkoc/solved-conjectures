import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting successive point stabilizers -/
namespace Green51StabilizerChain
open MulAction
variable (G : Type*) {α : Type*} [Group G] [MulAction G α]

/-- Fixing one more site is the point stabilizer inside the preceding subgroup. -/
def next (s : Set α) (x : α) :
    stabilizer (fixingSubgroup G s) x ≃ fixingSubgroup G (insert x s) where
  toFun g := ⟨g.val.val, (mem_fixingSubgroup_iff G).mpr (by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact g.property
    · exact (mem_fixingSubgroup_iff G).mp g.val.property y hy)⟩
  invFun g := ⟨⟨g.val,(mem_fixingSubgroup_iff G).mpr (fun y hy =>
    (mem_fixingSubgroup_iff G).mp g.property y (Set.mem_insert_of_mem x hy))⟩,
    (mem_fixingSubgroup_iff G).mp g.property x (Set.mem_insert x s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem step [Finite G] [Finite α] (s : Set α) (x : α) :
    Nat.card (fixingSubgroup G s) =
      Nat.card (orbit (fixingSubgroup G s) x) * Nat.card (fixingSubgroup G (insert x s)) := by
  classical
  let H := fixingSubgroup G s
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (orbit H x)
  let := Fintype.ofFinite (stabilizer H x)
  rw [←Nat.card_congr (next G s x)]
  simpa only [Nat.card_eq_fintype_card] using (card_orbit_mul_card_stabilizer_eq_card_group H x).symm
end Green51StabilizerChain
#print axioms Green51StabilizerChain.step
