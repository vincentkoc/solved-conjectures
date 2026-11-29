import Green51DirectionColumns
import Green51ColourCutExtension

/-! # Deletion-minimal obstructions and their shortest dual relations -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51DirectionColumns
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

def Critical (E : Finset G) : Prop := ¬ Colourable E ∧ ∀ T ⊂ E, Colourable T

omit [DecidableEq G] in
theorem critical_subset {D : Finset G} (bad : ¬ Colourable D) : ∃ E ⊆ D, Critical E := by
  classical
  let P := D.powerset.filter (fun T => ¬Colourable T)
  have hD : D ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),bad⟩
  obtain ⟨E,hE,least⟩ := exists_min_image P card ⟨D,hD⟩
  obtain ⟨sub,no⟩ := mem_filter.mp hE
  refine ⟨E,mem_powerset.mp sub,no,?_⟩
  intro T h
  by_contra fail
  have t : T ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (h.subset.trans (mem_powerset.mp sub)),fail⟩
  exact (not_lt_of_ge (least _ t)) (card_lt_card h)

theorem no_short {E : Finset G} (crit : Critical E) (S : Finset E) (nonempty : S.Nonempty)
    (few : S.card < 4) : (∑ i ∈ S, col (fun x : E => (x:G)) i) ≠ 0 := by
  classical
  intro h
  obtain ⟨l,hl⟩ := cut _ S h
  let emb : E ↪ G := Function.Embedding.subtype _
  have hits : E.filter (fun x => l x=1)=S.map emb := by
    ext x
    constructor
    · intro hx
      obtain ⟨he,one⟩ := mem_filter.mp hx
      have v := hl ⟨x,he⟩
      exact mem_map.mpr ⟨⟨x,he⟩,by by_contra hn; simp [hn,one] at v,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨i.property,by simpa [emb,hi] using hl i⟩
  have proper : E.filter (fun x => l x=0) ⊂ E := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    obtain ⟨i,hi⟩ := nonempty
    intro eq
    have hin : (i:G) ∈ E.filter (fun x => l x=0) := eq.symm ▸ i.property
    have hone : l i=1 := by simpa [hi] using hl i
    exact zero_ne_one ((mem_filter.mp hin).2.symm.trans hone)
  apply crit.1 (small_cut E l _ (crit.2 _ proper))
  simpa [hits] using few
end Green51CriticalColours

#print axioms Green51CriticalColours.Critical
#print axioms Green51CriticalColours.critical_subset
#print axioms Green51CriticalColours.no_short
