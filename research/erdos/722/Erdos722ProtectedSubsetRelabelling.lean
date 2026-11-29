import Erdos722UniformRefinementBlocks
import Mathlib.Algebra.Group.End

/-! # Relabelling equal-sized subsets while fixing previously exposed points -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Only the still available points are permuted. -/
theorem exists_perm_within {U A B : Finset X} (ha : A⊆U) (hb : B⊆U) (eq : A.card=B.card) :
    ∃ g : Perm X, (∀ x∉U,g x=x) ∧ A.map g.toEmbedding=B := by
  classical
  let A' := A.subtype (fun x => x∈U)
  let B' := B.subtype (fun x => x∈U)
  let inc : U ↪ X := Function.Embedding.subtype _
  have ea : A'.map inc=A := subtype_map_of_mem fun _ hx => ha hx
  have eb : B'.map inc=B := subtype_map_of_mem fun _ hx => hb hx
  have ce : A'.card=B'.card := by simpa only [←ea,←eb,card_map] using eq
  obtain ⟨u,hu⟩ := exists_perm_map A' B' ce
  let g := Perm.ofSubtype u
  refine ⟨g,fun x hx => Perm.ofSubtype_apply_of_not_mem u hx,?_⟩
  rw [←ea,←eb,←hu,map_map,map_map]
  congr 1
  ext x
  exact Perm.ofSubtype_apply_of_mem u x.property

/-- Precomposition preserves the counts of a block event inside every protected permutation sample. -/
theorem equal_conditional_hits {U A B : Finset X} (ha : A⊆U) (hb : B⊆U) (eq : A.card=B.card)
    (E : Finset (Perm X)) (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E))
    (T : Finset (Finset X)) :
    (E.filter fun g => A.map g.toEmbedding∈T).card=(E.filter fun g => B.map g.toEmbedding∈T).card := by
  classical
  obtain ⟨u,fix,hAB⟩ := exists_perm_within ha hb eq
  let imageOf (g : Perm X) := g*u
  have inj : Function.Injective imageOf := fun _ _ e => mul_right_cancel e
  have identifies : (E.filter fun g => B.map g.toEmbedding∈T).image imageOf =
      E.filter fun g => A.map g.toEmbedding∈T := by
    ext g
    constructor
    · intro h
      obtain ⟨σ,hσ,rfl⟩ := mem_image.mp h
      obtain ⟨inside,hit⟩ := mem_filter.mp hσ
      refine mem_filter.mpr ⟨(stable u σ fix).mpr inside,?_⟩
      rw [←hAB,map_map] at hit
      exact hit
    · intro h
      obtain ⟨inside,hit⟩ := mem_filter.mp h
      let σ := g*u⁻¹
      have back : imageOf σ=g := by simp [imageOf,σ]
      apply mem_image.mpr ⟨σ,?_,back⟩
      refine mem_filter.mpr ⟨(stable u σ fix).mp (by change imageOf σ∈E;simpa only [back]),?_⟩
      rw [←hAB,map_map]
      change A.map (imageOf σ).toEmbedding∈T
      simpa only [back] using hit
  rw [←identifies,card_image_of_injective _ inj]

#print axioms exists_perm_within
#print axioms equal_conditional_hits
end
end Erdos722.BlockRefinements
