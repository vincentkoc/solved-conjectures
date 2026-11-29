import Green51NineteenSpectrum
import Green51ExactTwentyCount

/-! # Counting incident nineteen- and twenty-point avoiding sets by the larger set -/

open Finset Green50Downsets Green51TenDimensions Green51TwentyLabelCount
open Green51CompletionRows
namespace Green51NineteenMass
local notation "V" => Cube 12

def Avoiding (A : Finset V) : Prop := A.card=19 ∧ ¬∃ p,FlatAt A p

def Flag := {p : Finset V × V // Avoiding p.1 ∧ p.2∈completions p.1}

private theorem completion_iff (A : Finset V) (x : V) :
    x∈completions A ↔ x∉A ∧ Extremal (insert x A) := by
  classical
  simp [completions]

private noncomputable def eraseFlag (B : {B : Finset V // Extremal B}) (x : ↥B.val) : Flag := by
  classical
  have hx := x.property
  have ext := B.property
  have ins := insert_erase hx
  refine ⟨(B.val.erase x.val,x.val),⟨?_,?_⟩,?_⟩
  · change (B.val.erase x.val).card=19
    rw [card_erase_of_mem hx,ext.1]
  · rintro ⟨p,flat⟩
    exact ext.2 ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) flat⟩
  · exact (completion_iff _ _).mpr ⟨notMem_erase _ _,by change Extremal (insert x.val (B.val.erase x.val));rw [ins];exact ext⟩

private noncomputable def extendFlag (w : Flag) : Σ B : {B : Finset V // Extremal B}, ↥B.val := by
  classical
  have h := (completion_iff _ _).mp w.property.2
  exact ⟨⟨insert w.val.2 w.val.1,h.2⟩,⟨w.val.2,mem_insert_self ..⟩⟩

private theorem twenty_per_type (T : Type) [Fintype T] :
    (∑ _ : T,(20 : ℕ)) = 20 * Nat.card T := by
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

/-- Each extremal twenty-point set is obtained by twenty marked one-point completions. -/
theorem flags : Nat.card Flag=20 * Nat.card {B : Finset V // Extremal B} := by
  classical
  let e : Flag ≃ (Σ B : {B : Finset V // Extremal B}, ↥B.val) := {
    toFun := extendFlag
    invFun := fun p => eraseFlag p.1 p.2
    left_inv := fun w => by
      apply Subtype.ext
      change ((insert w.val.2 w.val.1).erase w.val.2,w.val.2)=w.val
      exact Prod.ext (erase_insert ((completion_iff _ _).mp w.property.2).1) rfl
    right_inv := fun ⟨B,x⟩ => by
      apply Sigma.ext
      · apply Subtype.ext
        exact insert_erase x.property
      · apply (Subtype.heq_iff_coe_eq (fun z => by
          change z∈insert x.val (B.val.erase x.val) ↔ z∈B.val
          rw [insert_erase x.property])).mpr
        rfl }
  have term (B : {B : Finset V // Extremal B}) : Nat.card ↥B.val=20 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using B.property.1
  rw [Nat.card_congr e,Nat.card_sigma]
  calc
    _ = ∑ _ : {B : Finset V // Extremal B},20 := sum_congr rfl (fun B _ => term B)
    _ = _ := twenty_per_type _

end Green51NineteenMass
#print axioms Green51NineteenMass.flags
