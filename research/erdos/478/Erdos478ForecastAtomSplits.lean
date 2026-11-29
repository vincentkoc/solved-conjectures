import Erdos478ForecastAtoms

/-! # Allocating a forecast list between two next answers -/

namespace Erdos478.ForecastAtoms
open Finset
open scoped Classical
noncomputable section

/-- The two families of words share no extensions, even when the tails coincide. -/
theorem split_bound {s : Finset ℕ} {l : ℕ} (hl : l ∉ s) (a b : ℕ) :
    (1-rate l)*best s a + rate l*best s b ≤ best (insert l s) (a+b) := by
  obtain ⟨f,hf,cf,ef⟩ := attains s a
  obtain ⟨g,hg,cg,eg⟩ := attains s b
  let g' := g.image (insert l)
  have absent (t : Finset ℕ) (ht : t ∈ s.powerset) : l ∉ t :=
    fun h => hl (mem_powerset.mp ht h)
  have inj : Set.InjOn (insert l) (g : Set (Finset ℕ)) :=
    insert_erase_invOn.2.injOn.mono (fun t ht => absent t (hg ht))
  have disj : Disjoint f g' := by
    rw [disjoint_left]
    intro t ht hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact absent _ (hf ht) (mem_insert_self ..)
  have sub : f∪g' ⊆ (insert l s).powerset := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_powerset.mpr ((mem_powerset.mp (hf h)).trans (subset_insert ..))
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr (insert_subset_insert _ (mem_powerset.mp (hg hu)))
  have cg' : g'.card = g.card := card_image_of_injOn inj
  have size : (f∪g').card ≤ a+b := by
    rw [card_union_of_disjoint disj,cg']
    exact Nat.add_le_add cf cg
  apply le_trans _ (sum_le_best sub size)
  rw [ef,eg,sum_union disj,mul_sum,mul_sum]
  apply le_of_eq
  congr 1
  · exact sum_congr rfl (fun t ht => (unmarked hl (mem_powerset.mp (hf ht))).symm)
  · dsimp only [g']
    rw [sum_image inj]
    exact sum_congr rfl (fun t _ => (marked t hl).symm)

#print axioms split_bound
end
end Erdos478.ForecastAtoms
