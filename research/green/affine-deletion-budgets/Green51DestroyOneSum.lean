import Green51PairedMultiplicitySteps

/-! # Minimum deletions that remove a nonzero direction from an ordinary sumset -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity
open scoped Classical Pointwise
namespace Green51DeletionPolicy

theorem destroy_direction {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (nz : z ≠ 0) :
    ∃ B ⊆ A, 2*(A\B).card = (representatives A z).card ∧ z ∉ B+B := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hz
    exact nz (funext hz)
  have zi : z i=1 := (show ∀ u:ZMod 2,u ≠ 0 → u=1 by decide) _ hi
  let side := (representatives A z).filter (fun x => x i=0)
  have sub : side ⊆ A := fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have cost : A\(A\side) = side := by
    ext x
    simp only [mem_sdiff]
    constructor
    · tauto
    · intro h
      exact ⟨sub h,fun hh => hh.2 h⟩
  refine ⟨A\side,sdiff_subset,by rw [cost];exact matched_halves A z i zi,?_⟩
  intro hz
  obtain ⟨x,hx⟩ := card_pos.mp ((one_pair _ _).mpr hz)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  have a := mem_sdiff.mp h₁
  have b := mem_sdiff.mp h₂
  have ne : x i ≠ 0 := fun x0 => a.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨a.1,b.1⟩,x0⟩)
  have one : x i=1 := (show ∀ u:ZMod 2,u ≠ 0 → u=1 by decide) _ ne
  apply b.2
  apply mem_filter.mpr
  constructor
  · apply mem_filter.mpr
    exact ⟨b.1,by simpa only [←add_assoc,ZModModule.add_self,zero_add] using a.1⟩
  · rw [Pi.add_apply,zi,one]
    decide

theorem survive_nonzero {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (nz : z ≠ 0) (t : ℕ) :
    (∀ B ⊆ A,(A\B).card ≤ t → z ∈ B+B) ↔ 2*t < (representatives A z).card := by
  constructor
  · intro survives
    obtain ⟨B,inc,cost,gone⟩ := destroy_direction A z nz
    by_contra! low
    exact gone (survives B inc (by omega))
  · intro many B inc budget
    apply (one_pair B z).mp
    have loss := deletion_loss A B z
    omega

end Green51DeletionPolicy

#print axioms Green51DeletionPolicy.destroy_direction
#print axioms Green51DeletionPolicy.survive_nonzero
