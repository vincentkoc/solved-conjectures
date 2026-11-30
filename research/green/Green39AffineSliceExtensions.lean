import Mathlib

/-! # Counting extensions of a uniform subset that avoids prescribed incidences -/

open Finset
open scoped Classical

namespace Green39SliceExtensions

variable {G : Type*} [Fintype G]

noncomputable def good (Q : Finset G → Prop) (k : ℕ) : Finset (Finset G) :=
  (univ.powersetCard k).filter Q

noncomputable def extend (Q : Finset G → Prop) (S : Finset G) : Finset G :=
  univ.filter fun a => a ∉ S ∧ Q (insert a S)

@[simp] theorem mem_good {Q : Finset G → Prop} {k : ℕ} {S : Finset G} :
    S ∈ good Q k ↔ S.card=k ∧ Q S := by simp [good]

@[simp] theorem mem_extend {Q : Finset G → Prop} {a : G} {S : Finset G} :
    a ∈ extend Q S ↔ a ∉ S ∧ Q (insert a S) := by simp [extend]

/-- Each (k+1)-set has at most k+1 predecessors. Each legal new element
gives a different extension of the original k-set. -/
theorem count_step (Q : Finset G → Prop) (k d : ℕ)
    (h : ∀ S ∈ good Q k, d ≤ (extend Q S).card) :
    (good Q k).card*d ≤ (good Q (k+1)).card*(k+1) := by
  classical
  let I := fun (S T : Finset G) => S ⊆ T
  apply Finset.card_nsmul_le_card_nsmul (R:=ℕ) I
  · intro S hS
    let E := extend Q S
    have subset : E.image (fun a => insert a S) ⊆ (good Q (k+1)).bipartiteAbove I S := by
      intro T hT
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hT
      obtain ⟨out,ok⟩ := mem_extend.mp ha
      exact mem_filter.mpr ⟨mem_good.mpr
        ⟨by rw [card_insert_of_notMem out,(mem_good.mp hS).1],ok⟩,subset_insert _ _⟩
    have inj : Set.InjOn (fun a => insert a S) E := by
      intro a ha b hb eq
      change insert a S = insert b S at eq
      have inside : a ∈ insert b S := by rw [←eq]; exact mem_insert_self _ _
      exact (mem_insert.mp inside).resolve_right (mem_extend.mp ha).1
    exact (h S hS).trans ((card_image_of_injOn inj).ge.trans (card_le_card subset))
  · intro T hT
    have sub : (good Q k).bipartiteBelow I T ⊆ T.powersetCard k := by
      intro S hS
      obtain ⟨goodS,incl⟩ := mem_filter.mp hS
      exact mem_powersetCard.mpr ⟨incl,(mem_good.mp goodS).1⟩
    exact (card_le_card sub).trans (by rw [card_powersetCard,(mem_good.mp hT).1,Nat.choose_succ_self_right])

#print axioms count_step

end Green39SliceExtensions
