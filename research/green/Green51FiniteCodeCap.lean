import Green51TwentyExtremizers
import Green51AffineCodeOrbits

/-! # The finite equivalence-class count used by the twenty-point classification -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51AffineCodeOrbits
namespace Green51TwentyExtremizers
local notation "F" => ZMod 2
local notation "Code" => Submodule F (Cube 20)

/-- The upper bound of 21 coordinate-permutation classes in the even binary
[20,7,8] column of Bouyuklieva and Bouyukliev's Table 2. -/
def TableBound : Prop :=
  ∀ c : Fin 22 → Code, (∀ i, Optimal (c i)) →
    ∃ i j, i ≠ j ∧ Equivalent (c i) (c j)

private theorem equivalent_symm {n : ℕ} {C D : Submodule F (Cube n)} (h : Equivalent C D) :
    Equivalent D C := by
  obtain ⟨σ,rel⟩ := h
  refine ⟨σ.symm,fun z => ?_⟩
  simpa using (rel (fun i => z (σ.symm i))).symm

theorem exhaustive (bound : TableBound) (model : Fin 21 → Code)
    (eligible : ∀ k, Optimal (model k))
    (apart : ∀ {j k}, Equivalent (model j) (model k) → j=k)
    (C : Code) (valid : Optimal C) : ∃ k, Equivalent C (model k) := by
  let c : Fin 22 → Code := Fin.cases C model
  have all (i : Fin 22) : Optimal (c i) := Fin.cases valid eligible i
  obtain ⟨i,j,ne,eq⟩ := bound c all
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (ne rfl)
    | succ j => exact ⟨j,eq⟩
  | succ i =>
    cases j using Fin.cases with
    | zero => exact ⟨i,equivalent_symm eq⟩
    | succ j => exact False.elim (ne (congrArg Fin.succ (apart eq)))

end Green51TwentyExtremizers
#print axioms Green51TwentyExtremizers.exhaustive
