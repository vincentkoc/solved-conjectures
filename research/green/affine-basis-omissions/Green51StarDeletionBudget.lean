import Green51ThreeExceptionalBlocks

/-! # The cost of adding three exceptional blocks -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators
namespace Green51ShellCompletions
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem containing_count (P : Finset J) (e : J) (he : e ∈ P) {k : ℕ} (hk : 0 < k) :
    ((P.powersetCard k).filter fun S => e ∈ S).card = (P.card - 1).choose (k - 1) := by
  classical
  rw [←card_erase_of_mem he,←card_powersetCard]
  refine card_bij' (fun S _ => S.erase e) (fun S _ => insert e S) ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨hS,ec⟩ := mem_filter.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨erase_subset_erase e sub,by rw [card_erase_of_mem ec,sz]⟩
  · intro S h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    have no : e ∉ S := fun h => notMem_erase _ _ (sub h)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset he (sub.trans (erase_subset ..)),?_⟩,mem_insert_self ..⟩
    rw [card_insert_of_notMem no,sz];omega
  · exact fun S h => insert_erase (mem_filter.mp h).2
  · intro S h
    have no : e ∉ S := fun x => notMem_erase _ _ ((mem_powersetCard.mp h).1 x)
    simp [no]

theorem star_cost {k : ℕ} (size : Fintype.card J = 2 * k + 1) (hk : 0 < k)
    (e : J) (E : Finset (Finset J)) (pure : ∀ S ∈ E,S.card = k)
    (noCentre : ∀ S ∈ E,e ∉ S) :
    (2 * k).choose (k - 1) ≤ (repaired k e E).card + E.card * k := by
  classical
  let bad (U : Finset J) := (Uᶜ.powersetCard k).filter fun S => e ∈ S
  have each (U : Finset J) (hu : U ∈ E) : (bad U).card = k := by
    have num : Uᶜ.card - 1 = k := by rw [card_compl,size,pure U hu];omega
    dsimp only [bad]
    rw [containing_count _ e (mem_compl.mpr (noCentre U hu)) hk,num]
    simpa only [show k - 1 + 1 = k by omega] using Nat.choose_succ_self_right (k - 1)
  have cover : starLayer k e ⊆ repaired k e E ∪ E.biUnion bad := by
    intro S hs
    obtain ⟨layer,he⟩ := mem_filter.mp hs
    by_cases hit : ∀ U ∈ E,(U ∩ S).Nonempty
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,hit⟩))
    · push_neg at hit
      obtain ⟨U,hu,empty⟩ := hit
      refine mem_union_right _ (mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp layer).2⟩,he⟩⟩)
      intro x h
      exact mem_compl.mpr (fun hx => (Finset.nonempty_iff_ne_empty.mp ⟨x,mem_inter.mpr ⟨hx,h⟩⟩) empty)
  have cost := (card_le_card cover).trans (card_union_le _ _)
  have old : (starLayer k e).card = (2 * k).choose (k - 1) := by
    simpa [starLayer,size] using containing_count (univ : Finset J) e (mem_univ _) hk
  rw [←old]
  apply cost.trans (Nat.add_le_add_left _ _)
  calc (E.biUnion bad).card ≤ ∑ U ∈ E,(bad U).card := card_biUnion_le
       _ = ∑ _ ∈ E,k := sum_congr rfl each
       _ = E.card * k := by simp

end Green51ShellCompletions

#print axioms Green51ShellCompletions.containing_count
#print axioms Green51ShellCompletions.star_cost
