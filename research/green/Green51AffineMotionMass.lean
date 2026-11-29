import Green51ElevenConeMotions
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # Orbit–stabilizer for affine images of a finite set -/

open Finset Green50Downsets
namespace Green51ElevenCone
local notation "F" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq V]

noncomputable def asAffine : Motion V ≃ (V ≃ᵃ[F] V) where
  toFun g := AffineEquiv.ofLinearEquiv g.1 (0:V) g.2
  invFun f := (f.linear,f 0)
  left_inv g := by simp
  right_inv f := by
    ext x
    simp only [AffineEquiv.ofLinearEquiv_apply,vsub_eq_sub,sub_zero,vadd_eq_add]
    simpa only [vadd_eq_add,add_zero] using (f.map_vadd (0:V) x).symm

omit [DecidableEq V] in
theorem asAffine_apply (a : Motion V) (x : V) : asAffine a x=act a x := by
  simp [asAffine,act]

theorem orbit_count (A : Finset V) :
    Nat.card {B : Finset V // ∃ g : Motion V,A.image (act g)=B} *
      Nat.card {g : Motion V // A.image (act g)=A}=Nat.card (Motion V) := by
  classical
  let G := (V ≃ᵃ[F] V)
  let inst : MulAction G (Finset V) := {
    smul g B := B.image g
    one_smul B := by change B.image (fun x => x)=B; simp
    mul_smul g h B := by
      change B.image (fun x => g (h x))=(B.image h).image g
      simp only [Finset.image_image,Function.comp_def]
  }
  have eq (g : Motion V) : (asAffine g : G) • A=A.image (act g) := by
    change A.image (fun x => asAffine g x)=_
    simp only [asAffine_apply]
  let orbit : {B : Finset V // ∃ g : Motion V,A.image (act g)=B} ≃ MulAction.orbit G A :=
    Equiv.subtypeEquivRight (fun _ => by
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨asAffine g,eq g⟩
      · rintro ⟨g,rfl⟩
        exact ⟨asAffine.symm g,((eq _).symm.trans (by rw [Equiv.apply_symm_apply]))⟩)
  let stab : {g : Motion V // A.image (act g)=A} ≃ MulAction.stabilizer G A :=
    Equiv.subtypeEquiv asAffine (fun g => by change _ ↔ (asAffine g : G) • A=A; rw [eq])
  rw [Nat.card_congr orbit,Nat.card_congr stab,←Nat.card_prod]
  exact (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G A)).trans (Nat.card_congr asAffine.symm)

end Green51ElevenCone
#print axioms Green51ElevenCone.orbit_count
