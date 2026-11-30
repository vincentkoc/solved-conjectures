import Erdos478VariableEndpointExtension
import Mathlib.FieldTheory.SplittingField.Construction

/-! The resultant for two reciprocal rows is nonzero on every square-separated tuple of gap roots. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial IntermediateField LocalSpacing QuadraticPencils
noncomputable section

theorem separated_resultant {K : Type*} [Field K] [NumberField K] {s n : ℕ}
    (r k : Fin (s+n) → ℕ) (z : Fin (s+n) → K)
    (large : ∀ i,s+1<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (z i) (translatedGap ℚ (r i) (k i))=0)
    (a : Fin s → ℤ) (b : Fin n → ℤ) (na : a≠0) (nb : b≠0) :
    (X * numerator a (fun i => z (i.castAdd n))).resultant
      (numerator b (fun j => z (j.natAdd s))) ≠ 0 := by
  let f : K[X] := X * numerator a (fun i => z (i.castAdd n))
  let g : K[X] := numerator b (fun j => z (j.natAdd s))
  change f.resultant g ≠ 0
  let L := f.SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  let φ := algebraMap K L
  let u (i : Fin (s+n)) := φ (z i)
  have rootL (i) : aeval (u i) (translatedGap ℚ (r i) (k i))=0 := by
    change aeval ((IsScalarTower.toAlgHom ℚ K L) (z i)) _=0
    rw [aeval_algHom_apply,roots,map_zero]
  have pos (i) : 0<k i := (Nat.zero_le _).trans_lt (large i)
  have inj := separated_endpoints_injective r k u pos sep rootL
  have leftInj : Function.Injective (fun i : Fin s => u (i.castAdd n)) :=
    fun i j h => Fin.ext (Fin.mk.inj (inj h))
  apply resultant_ne_zero
  apply (Polynomial.isCoprime_map φ).mp
  apply coprime_of_no_common_split_root
  · have nz : f.map φ=X*numerator a (fun i : Fin s => u (i.castAdd n)) := by
      simp only [f,Polynomial.map_mul,map_X,map_numerator,u]
    rw [nz]
    exact mul_ne_zero X_ne_zero (numerator_ne_zero _ _ na leftInj)
  · exact SplittingField.splits f
  · intro t rt
    simp only [f,Polynomial.map_mul,map_X,map_numerator] at rt
    simp only [g,map_numerator]
    apply separated_rows_no_common_root a b (fun i : Fin s => u (i.castAdd n))
      (fun j : Fin n => u (j.natAdd s)) (fun j => precedingField u (j.natAdd s)) _ _ _ leftInj na nb t rt
    · intro j i
      apply mem_precedingField
      change i.val < s+j.val
      omega
    · intro i j h
      exact mem_precedingField u (show i.natAdd s < j.natAdd s from Nat.add_lt_add_left h s)
    · intro j
      exact preceding_degree_above (s+1) r k u large sep rootL _

#print axioms separated_resultant
end
end Erdos478.ProjectiveErasures
