import Green51RareDirectionsOnEveryFlat

/-! # Deleting points to break every member of a list of affine flats -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Module
open scoped Classical Pointwise
namespace Green51DeletionMenus

theorem joint_erasure {n : ℕ} (A : Finset (Cube n)) (v : ℕ)
    (menu : Finset (AffineSubspace (ZMod 2) (Cube n)))
    (small : ∀ S∈menu,∃ z∈S,z ≠ 0 ∧ (representatives A z).card ≤ v) :
    ∃ B ⊆ A,(A\B).card ≤ menu.card*(v/2) ∧ ∀ S∈menu,∃ z∈S,z ∉ B+B := by
  classical
  have sep (S) (hs : S∈menu) := erase_for_flat A S (small S hs)
  let erasures (S) := if hs : S∈menu then (sep S hs).choose else ∅
  have prop (S) (hs : S∈menu) : erasures S ⊆ A ∧ (erasures S).card ≤ v/2 ∧
      ∃ z∈S,z ∉ (A\erasures S)+(A\erasures S) := by
    simpa only [erasures,dif_pos hs] using (sep S hs).choose_spec
  let U := menu.biUnion erasures
  have allin : U ⊆ A := by
    intro x hx
    obtain ⟨S,hs,hit⟩ := mem_biUnion.mp hx
    exact (prop S hs).1 hit
  have cost : U.card ≤ menu.card*(v/2) := calc
    _ ≤ ∑ S ∈ menu,(erasures S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ menu,v/2 := sum_le_sum fun S hs => (prop S hs).2.1
    _ = _ := by simp
  have undo : A\(A\U)=U := by
    ext x
    simp only [mem_sdiff]
    constructor
    · tauto
    · intro hx
      exact ⟨allin hx,fun hh => hh.2 hx⟩
  refine ⟨A\U,sdiff_subset,by simpa only [undo] using cost,?_⟩
  intro S hs
  obtain ⟨z,hz,gone⟩ := (prop S hs).2.2
  have inside : erasures S ⊆ U := fun _ hx => mem_biUnion.mpr ⟨S,hs,hx⟩
  have smaller : A\U ⊆ A\erasures S := sdiff_subset_sdiff (Finset.Subset.refl _) inside
  refine ⟨z,hz,fun hit => gone ?_⟩
  obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp hit
  exact mem_add.mpr ⟨x,smaller hx,y,smaller hy,eq⟩

theorem defeat_shortlist {n k b : ℕ} (hk : k ≤ 2^n) (hb : b<n) :
    ∃ A : Finset (Cube n), A.card=k ∧
      ∀ menu : Finset (AffineSubspace (ZMod 2) (Cube n)),
      (∀ S∈menu,(S:Set (Cube n)).Nonempty ∧ n ≤ finrank (ZMod 2) S.direction+b) →
      ∃ B ⊆ A,(A\B).card ≤ menu.card*(capacity n k b/2) ∧ ∀ S∈menu,∃ z∈S,z ∉ B+B := by
  obtain ⟨A,sz,rare⟩ := worst_input hk hb
  refine ⟨A,sz,fun menu eligible => joint_erasure A _ menu ?_⟩
  intro S hs
  exact rare S (eligible S hs).1 (eligible S hs).2

end Green51DeletionMenus

#print axioms Green51DeletionMenus.joint_erasure
#print axioms Green51DeletionMenus.defeat_shortlist
