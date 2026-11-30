import FormalConjecturesUtil

/-! # Missing monochromatic doubles and Roth numbers

A centre whose double has no restricted representation cannot be the middle
term of a three-term progression within its own part. -/

open Finset
open scoped Classical

namespace Green25MissingDoubles

/-- Centres in `S` whose doubles are outside the specified sumset. -/
def missing (S U : Finset ℕ) : Finset ℕ :=
  S.filter fun x => x + x ∉ U

theorem free (A S U : Finset ℕ) (h : A.restrictedSumset ⊆ U) :
    ThreeAPFree (↑(A ∩ missing S U) : Set ℕ) := by
  intro a ha b hb c hc heq
  have ha' := mem_inter.mp ha
  have hb' := mem_inter.mp hb
  have hc' := mem_inter.mp hc
  by_contra hab
  have hac : a ≠ c := by omega
  apply (mem_filter.mp hb'.2).2
  apply h
  exact mem_image.mpr ⟨(a,c), mem_offDiag.mpr ⟨ha'.1,hc'.1,hac⟩, heq⟩

/-- The bound holds inside any chosen set of centres, including a shorter
interval when only sums up to a prescribed cutoff are counted. -/
theorem missing_le {T : Finset ℕ} (P : Finpartition T) (S : Finset ℕ) (hS : S ⊆ T) :
    #(missing S (P.parts.biUnion restrictedSumset)) ≤ #P.parts * addRothNumber S := by
  classical
  let U := P.parts.biUnion restrictedSumset
  let D := missing S U
  have cover : D ⊆ P.parts.biUnion (fun A => A ∩ D) := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := P.exists_mem (hS (mem_filter.mp hx).1)
    exact mem_biUnion.mpr ⟨A,hA,mem_inter.mpr ⟨hxA,hx⟩⟩
  calc
    #D ≤ #(P.parts.biUnion (fun A => A ∩ D)) := card_le_card cover
    _ ≤ ∑ A ∈ P.parts, #(A ∩ D) := card_biUnion_le
    _ ≤ ∑ _A ∈ P.parts, addRothNumber S := by
      apply sum_le_sum
      intro A hA
      have hf := free A S U (fun x hx => mem_biUnion.mpr ⟨A,hA,hx⟩)
      exact hf.le_addRothNumber (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).1)
    _ = #P.parts * addRothNumber S := by simp

/-- A lower bound for the actual represented doubles in the prescribed set. -/
theorem represented {T : Finset ℕ} (P : Finpartition T) (S : Finset ℕ) (hS : S ⊆ T) :
    #S ≤ #((S.image fun x => x+x) ∩ P.parts.biUnion restrictedSumset) +
      #P.parts * addRothNumber S := by
  classical
  let U := P.parts.biUnion restrictedSumset
  have card_split := S.card_filter_add_card_filter_not (fun x => x+x ∈ U)
  have image_eq : (S.filter fun x => x+x ∈ U).image (fun x => x+x) =
      (S.image fun x => x+x) ∩ U := by
    ext y
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨x,⟨hx,hU⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hU⟩
    · rintro ⟨⟨x,hx,rfl⟩,hU⟩
      exact ⟨x,⟨hx,hU⟩,rfl⟩
  have hinj : Function.Injective (fun x : ℕ => x+x) := by
    intro x y h
    change x+x = y+y at h
    omega
  have hcount := card_image_of_injective (S.filter fun x => x+x ∈ U) hinj
  rw [image_eq] at hcount
  have hmiss := missing_le P S hS
  change #(S.filter fun x => x+x ∉ U) ≤ _ at hmiss
  change #S ≤ #((S.image fun x => x+x) ∩ U) + _
  omega

end Green25MissingDoubles

#print axioms Green25MissingDoubles.free
#print axioms Green25MissingDoubles.missing_le
#print axioms Green25MissingDoubles.represented
