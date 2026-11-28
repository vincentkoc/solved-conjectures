import Green51FrameFibre

/-! # Labelled size of an affine orbit -/
open Finset Green51TwentyOrbitClassification Green50Downsets
namespace Green51FrameMass
local notation "V" => Cube 12

theorem orbit_mass (A : Finset V) :
    Nat.card {B : Finset V // SameOrbit A B} *
      Nat.card {a : Change // A.image (applyChange a)=A} = Nat.card Change := by
  classical
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective (fun l : V ≃ₗ[ZMod 2] V => (l : V → V)) DFunLike.coe_injective
  let : Finite Change := inferInstanceAs (Finite ((V ≃ₗ[ZMod 2] V) × V))
  let T := {B : Finset V // SameOrbit A B}
  let f (a : Change) : T := ⟨A.image (applyChange a),a.1,a.2,rfl⟩
  let := Fintype.ofFinite T
  have count (b : T) : Nat.card {a : Change // f a=b} =
      Nat.card {a : Change // A.image (applyChange a)=A} := by
    have e : {a : Change // f a=b} ≃ {a : Change // A.image (applyChange a)=b.val} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    exact (Nat.card_congr e).trans (same_fibre A b.val b.property)
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact congrArg (· * _) Nat.card_eq_fintype_card
end Green51FrameMass
#print axioms Green51FrameMass.orbit_mass
