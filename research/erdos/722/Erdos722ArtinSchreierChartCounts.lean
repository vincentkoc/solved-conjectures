import Erdos722QuadraticChartRows

/-! The classical shear coefficient takes each of its values twice, at u
and u+1. The two chart families therefore have different parameter counts. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

omit [Fintype K] in
theorem coefficient_eq (u v : K) : coefficient u=coefficient v ↔ u=v ∨ u=v+1 := by
  have fac : (u+v)*(u+(v+1))=coefficient u+coefficient v := by
    unfold coefficient
    ring_nf
    reduce_mod_char!
  rw [←char_two_balance,←fac,mul_eq_zero,char_two_balance,char_two_balance]

noncomputable def coefficients (K : Type*) [Field K] [Fintype K] : Finset K := univ.image coefficient

theorem twice_coefficients : 2*(coefficients K).card=Fintype.card K := by
  classical
  have fiber (b : K) (hb : b∈coefficients K) : (univ.filter (fun x : K ↦ coefficient x=b)).card=2 := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    have eq : (univ.filter (fun x : K ↦ coefficient x=coefficient u))={u,u+1} := by
      ext x
      simp [coefficient_eq]
    rw [eq]
    simp
  have all := card_eq_sum_card_fiberwise (s:=(univ : Finset K)) (t:=coefficients K) (f:=coefficient)
    (fun i hi ↦ mem_image_of_mem _ hi)
  rw [Finset.sum_congr rfl fiber] at all
  simpa [mul_comm] using all.symm

noncomputable def representative (w : ↥(coefficients K)) : K := (mem_image.mp w.property).choose

omit [CharP K 2] in
theorem representative_spec (w : ↥(coefficients K)) : coefficient (representative w)=w.val :=
  (mem_image.mp w.property).choose_spec.2

abbrev Parameter (K : Type*) [Field K] [Fintype K] := (Kˣ × ↥(coefficients K)) ⊕ (Kˣ × K)

theorem parameter_card : 2*Fintype.card (Parameter K)=3*Fintype.card K*(Fintype.card K-1) := by
  classical
  have h := twice_coefficients (K:=K)
  simp only [Parameter,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_units]
  nlinarith only [congrArg (fun z ↦ (Fintype.card K-1)*z) h]

#print axioms coefficient_eq
#print axioms coefficients
#print axioms twice_coefficients
#print axioms representative
#print axioms representative_spec
#print axioms Parameter
#print axioms parameter_card
end Erdos722.InversivePacking
