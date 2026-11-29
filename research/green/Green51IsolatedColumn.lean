import Green51NineteenColumns
import Green51NineteenSpectrum

/-! # Relation columns detected by one-point linear tests -/
open Finset Green50Downsets Green51SimplexSection Green51NineteenSymmetry
open Green51NineteenRelations Green51NineteenColumns Green51NineteenSpectrum
namespace Green51ElevenCone
local notation "F" => ZMod 2

theorem isolated_column {n d : ℕ} (s : Fin n → Cube 12)
    (e : Cube d ≃ₗ[F] (augmented s).ker) (i : Fin n) (L : F × Cube 12 →ₗ[F] F)
    (hit : ∀ j,L (1,s j)=if j=i then 1 else 0) : coordinates s e i=0 := by
  funext j
  rw [coordinates,dualCoordinates_apply]
  let z := e (Pi.single j 1)
  change z.val i=0
  have h := congrArg L z.property
  change L (∑ b,z.val b • ((1:F),s b))=L 0 at h
  rw [map_sum,map_zero] at h
  simpa only [map_smul,hit,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using h

theorem unique_row_of_isolated (k : ↥accepted) (i : Fin 19) (L : F × Cube 12 →ₗ[F] F)
    (hit : ∀ j,L (1,site k.val j)=if j=i then 1 else 0) : k.val=5 ∧ i=12 := by
  have z := isolated_column (site k.val) (parametrization k.val) i L hit
  rw [actual_column] at z
  have h0 : Green51ColumnGroup.vec (0:Green51ColumnGroup.Word)=0 := Green51FourSpace.decode_zero 6
  have hz := Green51ColumnGroup.vec.injective (z.trans h0.symm)
  exact (show ∀ s : Fin 23,s∈accepted → ∀ j : Fin 19,mask s j=0 → s=5 ∧ j=12 by decide +kernel)
    k.val k.property i hz

end Green51ElevenCone
#print axioms Green51ElevenCone.isolated_column
#print axioms Green51ElevenCone.unique_row_of_isolated
