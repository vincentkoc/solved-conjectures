import Green51MultilinearColumnDifferences

/-! # The translation directions acting trivially modulo a column space -/

open scoped Pointwise

open Finset Submodule Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51QuotientDirections

variable {V E : Type*} [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]

def translationSpace (φ : V → E) (U : Submodule F E) : Submodule F V where
  carrier := {w | ∀ x,φ (x + w) - φ x ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    have h := U.add_mem (hb (x + a)) (ha x)
    simpa only [add_assoc,sub_add_sub_cancel] using h
  smul_mem' := by
    intro a w hw
    rcases (show ∀ b : F,b = 0 ∨ b = 1 by decide) a with rfl|rfl
    · simp
    · simpa using hw

theorem translation_generators [DecidableEq V] (φ : V → E) (U : Submodule F E) (B : Finset V)
    (step : ∀ w ∈ B,∀ x,φ (x + w) - φ x ∈ U) {w : V} (within : w ∈ span F (B : Set V)) :
    ∀ x,φ (x + w) - φ x ∈ U := by
  have cover : span F (B : Set V) ≤ translationSpace φ U := span_le.mpr (fun w hw => step w hw)
  exact cover within

theorem fibre_rank {Q : Type*} [DecidableEq V] [DecidableEq Q] [Module.Finite F E]
    (D : Finset V) (π : V → Q) (φ : V → E) (U : Submodule F E)
    (within : ∀ x ∈ D,∀ y ∈ D,π x = π y → φ x - φ y ∈ U) :
    finrank F (span F (φ '' (D : Set V))) ≤ (D.image π).card + finrank F U := by
  classical
  let Z := D.image π
  choose u inside value using fun z : (↑Z : Type _) => mem_image.mp z.property
  let T := span F (Set.range (fun z : (↑Z : Type _) => φ (u z)))
  have bound : span F (φ '' (D : Set V)) ≤ U ⊔ T := by
    apply span_le.mpr
    rintro _ ⟨x,xd,rfl⟩
    let z : (↑Z : Type _) := ⟨π x,mem_image.mpr ⟨x,xd,rfl⟩⟩
    have a : φ x - φ (u z) ∈ U ⊔ T := (show U ≤ U ⊔ T from le_sup_left) (within x xd _ (inside z) (value z).symm)
    have b : φ (u z) ∈ U ⊔ T := (show T ≤ U ⊔ T from le_sup_right) (subset_span (Set.mem_range_self z))
    simpa using (U ⊔ T).add_mem a b
  have small : finrank F T ≤ Z.card := by
    simpa [T,Set.finrank] using (finrank_range_le_card (R := F) (fun z : (↑Z : Type _) => φ (u z)))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U T
  have first := Submodule.finrank_mono bound
  change _ ≤ Z.card + finrank F U
  omega

end Green51QuotientDirections

#print axioms Green51QuotientDirections.translation_generators
#print axioms Green51QuotientDirections.fibre_rank
