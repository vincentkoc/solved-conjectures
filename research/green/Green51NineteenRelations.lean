import Green51NineteenSites

/-! # A six-row basis for the affine relations of each nineteen-point model -/

open Finset Green50Downsets Green51SimplexSection
namespace Green51NineteenRelations
local notation "F" => ZMod 2

private theorem zero_generator (k : Fin 23) (i : Fin 6) :
    augmented (site k) (generator k i)=0 := by
  change (∑ j,generator k i j • ((1:F),site k j))=0
  fin_cases k <;> fin_cases i <;> decide +kernel

def systematic (k : Fin 23) : Cube 6 →ₗ[F] (augmented (site k)).ker :=
  Fintype.linearCombination F (fun i => ⟨generator k i,zero_generator k i⟩)

private theorem tail (k : Fin 23) : ∀ i j : Fin 6,
    generator k i ⟨13+j.val,by omega⟩ = if i=j then 1 else 0 := by
  fin_cases k <;> decide +kernel

theorem systematic_tail (k : Fin 23) (x : Cube 6) (j : Fin 6) :
    (systematic k x).val ⟨13+j.val,by omega⟩=x j := by
  simp [systematic,Fintype.linearCombination_apply,Finset.sum_apply,tail,mul_ite]

noncomputable def parametrization (k : Fin 23) : Cube 6 ≃ₗ[F] (augmented (site k)).ker := by
  have hi : Function.Injective (systematic k) := by
    intro x y h
    funext j
    rw [←systematic_tail k x j,←systematic_tail k y j,h]
  exact LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [dimension];simp [Cube])).mp hi⟩

theorem basis_image (k : Fin 23) (i : Fin 6) :
    (parametrization k (Pi.single i 1)).val=generator k i := by
  change ((Fintype.linearCombination F (fun j => (⟨generator k j,zero_generator k j⟩ :
    (augmented (site k)).ker))) (Pi.single i 1)).val=_
  simp

end Green51NineteenRelations
#print axioms Green51NineteenRelations.parametrization
#print axioms Green51NineteenRelations.basis_image
