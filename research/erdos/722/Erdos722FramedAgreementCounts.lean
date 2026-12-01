import Erdos722SubfieldIndexSpectrum
import Erdos722FramedSublineEmbeddings

/-! The complete agreement set of two interpolants with a common frame
is the projective line over their field equalizer, in the source chart. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint Sublines SublineInterpolation SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K]

noncomputable def agreementPoints (u v : OnePoint K ↪ OnePoint L) :=
  univ.filter fun x ↦ u x=v x

noncomputable def framedLine (a : GL (Fin 2) K) (U : Subfield K) : Finset (OnePoint K) :=
  letI : Fintype U := Fintype.ofFinite U
  subline U.subtype (Equiv.refl _) a

theorem affine_mem_line (a : GL (Fin 2) K) (U : Subfield K) (x : K) :
    a • (↑x : OnePoint K)∈framedLine a U ↔ x∈U := by
  classical
  simp only [framedLine,subline,mem_image,mem_univ,true_and,Equiv.refl_symm,Equiv.refl_apply,(MulAction.injective a).eq_iff]
  constructor
  · rintro ⟨z,hz⟩
    cases z with
    | infty => contradiction
    | coe w => exact (OnePoint.coe_eq_coe.mp hz) ▸ w.property
  · intro hx
    exact ⟨↑(⟨x,hx⟩ : U),rfl⟩

theorem infinity_mem_line (a : GL (Fin 2) K) (U : Subfield K) : a • (∞ : OnePoint K)∈framedLine a U := by
  classical
  let : Fintype U := Fintype.ofFinite U
  unfold framedLine subline
  exact mem_image.mpr ⟨(∞ : OnePoint U),mem_univ _,rfl⟩

theorem framedLine_injective (a : GL (Fin 2) K) : Function.Injective (framedLine a) := by
  intro U V eq
  ext x
  rw [←affine_mem_line a,←affine_mem_line a,eq]

theorem agree_interpolants (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f g : K →+* L) :
    agreementPoints (interpolant a b f) (interpolant a b g)=framedLine a (f.eqLocusField g) := by
  ext y
  let x := a⁻¹ • y
  have h : a • x=y := smul_inv_smul a y
  rw [←h]
  simp only [agreementPoints,mem_filter,mem_univ,true_and,interpolant_at,(MulAction.injective b).eq_iff]
  cases x with
  | infty => exact iff_of_true rfl (infinity_mem_line _ _)
  | coe z => rw [affine_mem_line];exact OnePoint.coe_eq_coe

theorem agreement_line_multiplicity [Fintype L] (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) (U : Subfield K) :
    Nat.card {g : K →+* L // agreementPoints (interpolant a b f) (interpolant a b g)=framedLine a U}=
      (fieldIndex U).totient := by
  have eq (g : K →+* L) : agreementPoints (interpolant a b f) (interpolant a b g)=framedLine a U ↔ f.eqLocusField g=U := by
    rw [agree_interpolants,(framedLine_injective a).eq_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
  exact specified_agreement_field f U

#print axioms agreementPoints
#print axioms framedLine
#print axioms affine_mem_line
#print axioms infinity_mem_line
#print axioms framedLine_injective
#print axioms agree_interpolants
#print axioms agreement_line_multiplicity
end Erdos722.EmbeddingAgreements
