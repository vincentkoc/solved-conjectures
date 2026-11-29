import Erdos722SteinerBlockContacts

/-! Old common blocks meeting either exposed image under a single global point relabelling. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem touching_union (A B : Finset X) (W : Finset (Finset X)) :
    (touching (A∪B) W).card ≤ (touching A W).card+(touching B W).card := by
  have sub : touching (A∪B) W ⊆ touching A W ∪ touching B W := by
    intro H h
    obtain ⟨hw,no⟩ := mem_filter.mp h
    obtain ⟨x,hx,hab⟩ := not_disjoint_iff.mp no
    rcases mem_union.mp hab with ha|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,not_disjoint_iff.mpr ⟨x,hx,ha⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,not_disjoint_iff.mpr ⟨x,hx,hb⟩⟩)
  exact (card_le_card sub).trans (card_union_le ..)

omit [DecidableEq X] in
theorem mapped_contact_iff (H A : Finset X) (g : Perm X) :
    ¬Disjoint H (A.map g.toEmbedding) ↔ ¬Disjoint A (H.map g.symm.toEmbedding) := by
  rw [not_disjoint_iff,not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,mem⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp mem
    exact ⟨y,hy,mem_map.mpr ⟨g y,hx,g.symm_apply_apply y⟩⟩
  · rintro ⟨y,hy,mem⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
    exact ⟨x,hx,mem_map.mpr ⟨g.symm x,hy,g.apply_symm_apply x⟩⟩

theorem sum_mapped_contacts (D W : Finset (Finset X)) (g : Perm X) :
    (∑ A∈D,(touching (A.map g.toEmbedding) W).card) =
      ∑ H∈W,(touching (H.map g.symm.toEmbedding) D).card := by
  simp only [touching,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  apply sum_congr rfl
  intro A _
  simp only [mapped_contact_iff H A g]

theorem old_contact_sum {v t k : ℕ} {D : Finset (Finset (Fin v))} (d : D.IsBlockDesign t k)
    (ht : 1≤t) (tk : t≤k) (g : Perm (Fin v)) (W : Finset (Finset (Fin v))) (size : ∀ H∈W,H.card=k) :
    v*(∑ A∈D,(touching (A.map g.toEmbedding) W).card) ≤ W.card*k*k*D.card := by
  rw [sum_mapped_contacts,mul_sum]
  calc
    _ ≤ ∑ _H∈W,k*k*D.card := by
      apply sum_le_sum
      intro H hH
      simpa only [card_map,size H hH] using canonical_contact_bound d ht tk (H.map g.symm.toEmbedding)
    _ = _ := by simp [mul_assoc]

#print axioms touching_union
#print axioms mapped_contact_iff
#print axioms sum_mapped_contacts
#print axioms old_contact_sum
end
end Erdos722.PoissonOverlap
