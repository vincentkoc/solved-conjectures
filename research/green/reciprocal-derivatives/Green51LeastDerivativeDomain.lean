import Green51TwoPreimageObstruction
import Green51FourReciprocalCharts
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The least binary dimension supporting surjective derivatives -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Green50Downsets Green51FibreGraphs
open scoped Classical
local notation "F" => ZMod 2

theorem complete_coordinates {U W V K : Type*}
    [AddCommGroup U] [AddCommGroup W] [AddCommGroup V] [AddCommGroup K]
    (a : U ≃+ W) (b : V ≃+ K) {f : W→V} (good : Complete f) :
    Complete (b ∘ f ∘ a) := by
  refine ⟨b.surjective.comp (good.1.comp a.surjective),?_⟩
  intro w nw z
  obtain ⟨v,rfl⟩ := b.surjective z
  obtain ⟨x,hx⟩ := good.2 (a w) (a.map_ne_zero_iff.mpr nw) v
  obtain ⟨t,rfl⟩ := a.surjective x
  exact ⟨t,by simpa [Function.comp_def] using congrArg b hx⟩

theorem cube_complete {n : ℕ} (hn : 2≤n) : ∃ f : Cube (n+2)→Cube n, Complete f := by
  let E := GaloisField 2 n
  letI : NeZero n := ⟨by omega⟩
  letI : Fintype E := Fintype.ofFinite _
  have eDim : Module.finrank F E=n := GaloisField.finrank 2 (by omega)
  have size : 2<Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K:=F),eDim,ZMod.card]
    have four := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega
  obtain ⟨f,good⟩ := complete_four size
  let a := (LinearEquiv.ofFinrankEq (R:=F) (Cube (n+2)) (E×Four) (by simp [Cube,Four,Module.finrank_prod,eDim])).toAddEquiv
  let b := (LinearEquiv.ofFinrankEq (R:=F) E (Cube n) (by simp [Cube,eDim])).toAddEquiv
  exact ⟨_,complete_coordinates a b good⟩

theorem least_dimension {n : ℕ} (hn : 2≤n) :
    IsLeast {k : ℕ | ∃ f : Cube k→Cube n, Complete f} (n+2) :=
  ⟨cube_complete hn,fun _ ⟨_,good⟩ => cube_lower hn good⟩

theorem least_positive_dimension {n : ℕ} (hn : 2≤n) :
    IsLeast {k : ℕ | 0<k ∧ ∃ f : Cube k→Cube n, coversDerivatives f} (n+2) := by
  obtain ⟨f,hf⟩ := cube_complete hn
  exact ⟨⟨by omega,f,hf.2⟩,fun _ ⟨pos,_,good⟩ => positive_cube_lower hn pos good⟩

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.complete_coordinates
#print axioms Green51ReciprocalLabels.cube_complete
#print axioms Green51ReciprocalLabels.least_dimension
#print axioms Green51ReciprocalLabels.least_positive_dimension
