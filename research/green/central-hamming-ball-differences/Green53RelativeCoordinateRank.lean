import Green53ShortBasisRelations

/-! # Coordinate surjectivity relative to a fixed set of readings -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

def relative_independence {n : ℕ} {J : Type*} [DecidableEq J] (a : J → Cube n →ₗ[F] F)
    (C : Finset J) (D : ℕ) : Prop :=
  ∀ T : Finset J, T.Nonempty → (T \ C).card ≤ D → ∑ j ∈ T, a j ≠ 0

theorem local_onto {n : ℕ} {J : Type*} [DecidableEq J] (a : J → Cube n →ₗ[F] F)
    (P : Finset J) (free : ∀ T ⊆ P, T.Nonempty → ∑ j ∈ T, a j ≠ 0) :
    Function.Surjective (coordinate_map a P) := by
  classical
  let b (j : P) := a j.val
  have ind : short_relation_free b P.card := by
    intro T live _
    let U := T.image Subtype.val
    have sub : U ⊆ P := by rintro _ h; obtain ⟨v,_,rfl⟩ := mem_image.mp h; exact v.property
    have test := free U sub (live.image _)
    change ∑ j ∈ T.image Subtype.val, a j ≠ 0 at test
    rw [sum_image (fun _ _ _ _ eqn => Subtype.ext eqn)] at test
    exact test
  have onto := sparse_onto b ind univ (by simp)
  intro y
  obtain ⟨x,hx⟩ := onto (fun i => y i.val)
  refine ⟨x,funext fun j => ?_⟩
  exact congrFun hx ⟨j,mem_univ _⟩

theorem relative_onto {n : ℕ} {J : Type*} [DecidableEq J] (a : J → Cube n →ₗ[F] F)
    (C P : Finset J) (D : ℕ) (free : relative_independence a C D) (small : (P \ C).card ≤ D) :
    Function.Surjective (coordinate_map a P) := by
  apply local_onto
  intro T sub live
  apply free T live
  exact (card_le_card (sdiff_subset_sdiff sub (Subset.rfl : C ⊆ C))).trans small

end Green53PairedComplements

#print axioms Green53PairedComplements.relative_independence
#print axioms Green53PairedComplements.local_onto
#print axioms Green53PairedComplements.relative_onto
