import Green49CosetInformationSets

/-! # Partial coverage by parallel binary affine subspaces -/

open Finset
open scoped Classical Pointwise

namespace Green49PartialCosetSlices

open Green49CosetInformationSets

/-- Restriction of an ambient word to the selected coordinates. -/
def read {n : ℕ} (J : Finset (Fin n)) (x : 𝔽₂ n) : J → F := fun i => x i.val

/-- In any one information-coordinate fibre, each translate supplies at most one word. -/
theorem one_per_translate {n : ℕ} (J : Finset (Fin n)) (W : Submodule F (𝔽₂ n))
    (inj : Function.Injective (readMap W J)) (T S : Finset (𝔽₂ n))
    (covered : (S : Set (𝔽₂ n)) ⊆ (T : Set (𝔽₂ n)) + W)
    (same : ∀ x ∈ S, ∀ y ∈ S, read J x = read J y) : S.card ≤ T.card := by
  classical
  have repr (x : S) : ∃ t : T, ∃ w : W, t.val + w.val = x.val := by
    obtain ⟨t, ht, w, hw, eq⟩ := covered x.property
    exact ⟨⟨t, ht⟩, ⟨w, hw⟩, eq⟩
  choose t w eq using repr
  have unique : Function.Injective t := by
    intro x y h
    have he (j : J) := congrFun (same x.val x.property y.val y.property) j
    have we : w x = w y := by
      apply inj
      funext j
      apply add_left_cancel (a := (t x).val j.val)
      calc
        (t x).val j.val + (w x).val j.val = x.val j.val := congrFun (eq x) j.val
        _ = y.val j.val := he j
        _ = (t x).val j.val + (w y).val j.val := by rw [h]; exact (congrFun (eq y) j.val).symm
    exact Subtype.ext (by rw [← eq x, ← eq y, h, we])
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective t unique

/-- For arbitrary input sets, truncate the size of each pivot fibre at the translate budget. -/
theorem truncated_fibre_bound {n : ℕ} (J : Finset (Fin n)) (W : Submodule F (𝔽₂ n))
    (inj : Function.Injective (readMap W J)) (A T : Finset (𝔽₂ n)) :
    (A.filter (fun x => x ∈ (T : Set (𝔽₂ n)) + W)).card ≤
      ∑ u : J → F, min T.card (A.filter (fun x => read J x = u)).card := by
  classical
  let C := A.filter (fun x => x ∈ (T : Set (𝔽₂ n)) + W)
  change C.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := read J) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro u _
  apply le_min
  · apply one_per_translate J W inj
    · intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).1).2
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · apply card_le_card
    intro x hx
    obtain ⟨hc, hu⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1, hu⟩

end Green49PartialCosetSlices

#print axioms Green49PartialCosetSlices.one_per_translate
#print axioms Green49PartialCosetSlices.truncated_fibre_bound
