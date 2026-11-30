import Mathlib

/-! Computing a compositum in either order compares the two splitting degrees. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {F : Type*} [Field F]

theorem two_stage_splitting_degree (f g : F[X]) (hf : f≠0) (hg : g≠0)
    (E : Type*) [Field E] [Algebra F E] [IsSplittingField F E f] :
    Module.finrank F E * Module.finrank E (g.map (algebraMap F E)).SplittingField =
      Module.finrank F (f*g).SplittingField := by
  let D := (g.map (algebraMap F E)).SplittingField
  have : IsSplittingField F D (f*g) := IsSplittingField.mul (K:=E) D f g hf hg
  rw [Module.finrank_mul_finrank F E D]
  exact (IsSplittingField.algEquiv D (f*g)).toLinearEquiv.finrank_eq

theorem radical_base_change_degree (f : F[X]) (hf : f≠0) (a : F) {d : ℕ} (hd : 0<d)
    {ζ : F} (hζ : IsPrimitiveRoot ζ d)
    (h : Irreducible ((X : f.SplittingField[X])^d-C (algebraMap F f.SplittingField a)))
    (B : Type*) [Field B] [Algebra F B] [IsSplittingField F B (X^d-C a)] :
    Module.finrank B (f.map (algebraMap F B)).SplittingField = Module.finrank F f.SplittingField := by
  let g : F[X] := X^d-C a
  have mon : g.Monic := monic_X_pow_sub_C _ hd.ne'
  have hg : Irreducible g := mon.irreducible_of_irreducible_map (algebraMap F f.SplittingField) g
    (by simpa [g] using h)
  have hζ' := hζ.map_of_injective (algebraMap F f.SplittingField).injective
  have left := two_stage_splitting_degree f g hf mon.ne_zero f.SplittingField
  have right := two_stage_splitting_degree g f mon.ne_zero hf B
  have base : Module.finrank F B=d :=
    finrank_of_isSplittingField_X_pow_sub_C ⟨ζ,(mem_primitiveRoots hd).mpr hζ⟩ hg B
  have extdeg : Module.finrank f.SplittingField (g.map (algebraMap F f.SplittingField)).SplittingField=d := by
    let E := f.SplittingField
    let q := g.map (algebraMap F E)
    have eq : q=X^d-C (algebraMap F E a) := by simp [q,g,E]
    have : IsSplittingField E q.SplittingField (X^d-C (algebraMap F E a)) := eq ▸ inferInstanceAs
      (IsSplittingField E q.SplittingField q)
    exact finrank_of_isSplittingField_X_pow_sub_C ⟨_,(mem_primitiveRoots hd).mpr hζ'⟩ h q.SplittingField
  rw [extdeg,mul_comm (Module.finrank F f.SplittingField) d] at left
  rw [base,mul_comm g f] at right
  exact Nat.eq_of_mul_eq_mul_left hd (right.trans left.symm)

#print axioms two_stage_splitting_degree
#print axioms radical_base_change_degree
end
end CunninghamChain.JonesMonodromy
