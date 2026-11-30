import Green51SixMatchingFrequencies

/-! # Every matching on six vertices lies in one of the fifteen perfect matchings -/

open scoped Pointwise

open Finset Green51SixBlocks Green51MatchingFrequency
namespace Green51ExactFourMatchingLoss

def onFrame (b : Factor) (x : Fin 3 → Bool) := (univ.filter (fun j => x j)).image (edgeAt b)

theorem encode_subset {M : Finset Edge} {b : Factor} (sub : M⊆matching b) :
    onFrame b (fun j => decide (edgeAt b j∈M))=M := by
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact of_decide_eq_true (mem_filter.mp hj).2
  · intro he
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub he)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,decide_eq_true he⟩,rfl⟩

private theorem extension_table : ∀ f : Factor,∀ x : Fin 3 → Bool,∀ e : Edge,
    (∀ i∈onFrame f x,i≠e → Disjoint (endpoints i) (endpoints e)) →
    ∃ g : Factor,insert e (onFrame f x) ⊆ matching g := by
  decide +kernel

theorem extends_to_frame (M : Finset Edge) (hm : IsMatching M) : ∃ b : Factor,M⊆matching b := by
  classical
  induction M using Finset.induction with
  | empty => exact ⟨0,empty_subset _⟩
  | insert e M he ih =>
    obtain ⟨b,hb⟩ := ih (matching_mono hm (subset_insert _ _))
    have h := extension_table b (fun j => decide (edgeAt b j∈M)) e
    rw [encode_subset hb] at h
    exact h (fun i hi ne => hm i (mem_insert_of_mem hi) e (mem_insert_self _ _) ne)

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.encode_subset
#print axioms Green51ExactFourMatchingLoss.extends_to_frame
