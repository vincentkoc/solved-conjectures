import CunninghamJonesQuarticResolvent
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Degree constraints for roots in a quadratic subfield of a quartic splitting field. -/
namespace CunninghamChain.QuarticGalois
open Polynomial IntermediateField Module
open scoped IntermediateField
noncomputable section

theorem degree_dvd_of_root {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {f : F[X]} (irr : Irreducible f) (mon : f.Monic) {x : E} (hx : aeval x f=0) :
    f.natDegree ∣ finrank F E := by
  rw [minpoly.eq_of_irreducible_of_monic irr hx mon]
  exact minpoly.degree_dvd (.of_finite F x)

theorem square_field_degree {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] {a : ℚ}
    (ns : ¬IsSquare a) {x : E} (sq : x^2=algebraMap ℚ E a) :
    finrank ℚ ℚ⟮x⟯=2 := by
  let P : ℚ[X] := X^2-C a
  have mon : P.Monic := monic_X_pow_sub_C _ (by decide)
  have irr : Irreducible P := X_pow_sub_C_irreducible_of_prime (by decide) (fun y h =>
    ns ⟨y,by rw [←h,pow_two]⟩)
  have root : aeval x P=0 := by simp [P,sq]
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x),
      ←minpoly.eq_of_irreducible_of_monic irr root mon]
  exact natDegree_X_pow_sub_C

theorem no_small_field_root {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (two : finrank ℚ E=2) {m : ℚ} (qi : Irreducible (quartic m)) (ri : Irreducible (resolvent m)) :
    (∀ x : E, (quartic (algebraMap ℚ E m)).eval x≠0) ∧
    (∀ x : E, (resolvent (algebraMap ℚ E m)).eval x≠0) := by
  constructor
  · intro x hx
    have hz : aeval x (quartic m)=0 := by rwa [←eval_map_algebraMap,map_quartic]
    have dvd := degree_dvd_of_root qi (quartic_shape m).1 hz
    rw [(quartic_shape m).2,two] at dvd
    omega
  · intro x hx
    have hz : aeval x (resolvent m)=0 := by rwa [←eval_map_algebraMap,map_resolvent]
    have dvd := degree_dvd_of_root ri (resolvent_shape m).1 hz
    rw [(resolvent_shape m).2,two] at dvd
    omega

#print axioms square_field_degree
#print axioms no_small_field_root
end
end CunninghamChain.QuarticGalois
