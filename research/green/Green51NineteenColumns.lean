import Green51ColumnOrder
import Green51ColumnData
import Green51NineteenRelations

/-! # The column multiplicities of the nineteen-point affine models -/

open Finset Green50Downsets Green51SimplexSection Green51ColumnFibres
open Green51NineteenRelations Green51NineteenSymmetry Green51ColumnGroup
namespace Green51NineteenColumns

theorem actual_column (k : Fin 23) (i : Fin 19) :
    coordinates (site k) (parametrization k) i=vec (mask k i) := by
  funext j
  rw [coordinates,dualCoordinates_apply]
  change (parametrization k (Pi.single j 1)).val i=_
  rw [basis_image]
  have bits (t : Fin 23) : ∀ a : Fin 19,∀ b : Fin 6,
      generator t b a=Green51FourSpace.decode 6 (mask t a).val b := by
    fin_cases t <;> decide +kernel
  exact bits k i j

private theorem census (k : Fin 23) : ∀ x : Word,
    (univ.filter (fun i : Fin 19 => mask k i=x)).card=multiplicity k x := by
  fin_cases k <;> decide +kernel

theorem actual_count (k : Fin 23) (v : Cube 6) :
    Fintype.card (Fibre (coordinates (site k) (parametrization k)) v) = multiplicity k (vec.symm v) := by
  obtain ⟨x,rfl⟩ := vec.surjective v
  simp only [Equiv.symm_apply_apply,Fibre,Fintype.card_subtype,actual_column,EmbeddingLike.apply_eq_iff_eq]
  exact census k x

private theorem factorials (k : Fin 23) :
    ∏ x : Word,(multiplicity k x).factorial=fibreFactor k := by fin_cases k <;> decide +kernel

/-- The multiplicity factor accounts for site permutations with identical relation columns. -/
theorem count (k : Fin 23) :
    Nat.card (Green51SiteStabilizer.group (site k))=
      Nat.card (Green51ColumnGroup.group (multiplicity k)) * fibreFactor k := by
  classical
  rw [symmetry_count (site k) (parametrization k) (0:Fin 19)]
  simp_rw [actual_count]
  apply congrArg₂ Nat.mul
  · apply Nat.card_congr
    refine (Equiv.subtypeEquivRight (fun u => ?_)).trans (equivalence (multiplicity k))
    constructor
    · intro h x
      simpa using (h (vec x)).symm
    · intro h c
      simpa using (h (vec.symm c)).symm
  · rw [←vec.prod_comp (fun v => (multiplicity k (vec.symm v)).factorial)]
    simpa using factorials k

end Green51NineteenColumns
#print axioms Green51NineteenColumns.actual_column
#print axioms Green51NineteenColumns.actual_count
#print axioms Green51NineteenColumns.count
