import Green51OptimalQuotientPlateau

/-! # Lifting a prescribed list of binary marks with their multiplicities -/

open Finset Module Green51QuotientLifts
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2

/-- Each marked slot corresponds to one distinct point upstairs. -/
theorem lift_list {d m : ℕ} (bits : 3≤ m) (f : Fin (2^m) → (Fin d → F)) :
    let n := 4*m-2+d
    ∃ (a : Fin (2^m) ↪ (Fin n → F)) (P : (Fin n → F) →ₗ[F] (Fin d → F)),
      (∀ i, P (a i)=f i) ∧
      ∀ (W : Submodule F (Fin n → F)) (x : Fin n → F),
        x +ᵥ (W:Set (Fin n → F)) ⊆ ↑(univ.image a+univ.image a) → finrank F W≤2 := by
  classical
  let v := 4*m-2
  let V := Fin v → F
  let Z := Fin d → F
  obtain ⟨S,card,avoid⟩ := Green51BCHCompression.affine_examples v (by dsimp [v];omega)
  have k : S.card=2^m := by simpa only [show (v+2)/4=m by dsimp [v];omega] using card
  let e : Fin (2^m) ≃ ↥S := Fintype.equivOfCardEq (by simpa using k.symm)
  let E : (V×Z) ≃ₗ[F] (Fin (v+d) → F) := LinearEquiv.ofFinrankEq _ _ (by simp [V,Z,finrank_prod])
  let a : Fin (2^m) ↪ (Fin (v+d) → F) := ⟨fun i => E ((e i).val,f i), fun i j h =>
    e.injective (Subtype.ext (congrArg Prod.fst (E.injective h)))⟩
  let P := (LinearMap.snd F V Z).comp E.symm.toLinearMap
  let R := (LinearMap.fst F V Z).comp E.symm.toLinearMap
  have pv (i) : P (a i)=f i := congrArg Prod.snd (E.symm_apply_apply ((e i).val,f i))
  have rv (i) : R (a i)=(e i).val := congrArg Prod.fst (E.symm_apply_apply ((e i).val,f i))
  have back : (univ.image a).image R=S := by
    ext x; constructor
    · intro h
      obtain ⟨_,hi,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact rv i ▸ (e i).property
    · intro hx
      obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨a i,mem_image_of_mem _ (mem_univ _),(rv i).trans (congrArg Subtype.val h)⟩
  refine ⟨a,P,pv,lifts_avoid _ R ?_ ?_⟩
  · rw [back,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin,k]
  · rwa [back]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.lift_list
