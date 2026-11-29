import Green51PrescribedGraph
import Green51BCHPlateau

/-! # Prescribed linear images at logarithmic dimension cost -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientLifts
local notation "F" => ZMod 2

/-- A prescribed nonempty image can be realized at any allowed label count
inside a product with a logarithmic-dimensional binary cube. -/
theorem mark_in_cube {d k m : ℕ} (B : Finset (Fin d → F)) (non : B.Nonempty)
    (fits : B.card ≤ k) (bits : 2 ≤ m) (room : k ≤ 2^m) :
    ∃ A : Finset ((Fin (4*m-2) → F) × (Fin d → F)), A.card=k ∧ A.image Prod.snd=B ∧
      ∀ (W : Submodule F ((Fin (4*m-2) → F) × (Fin d → F))) (x : (Fin (4*m-2) → F) × (Fin d → F)),
        x +ᵥ (W:Set ((Fin (4*m-2) → F) × (Fin d → F))) ⊆ ↑(A+A) → finrank F W≤2 := by
  obtain ⟨T,cnt,small⟩ := Green51BCHCompression.affine_examples (4*m-2) (by omega)
  have size : k≤T.card := by rw [cnt,show (4*m-2+2)/4=m by omega]; exact room
  obtain ⟨S,st,sz⟩ := exists_subset_card_eq size
  have avoid : ∀ (W : Submodule F (Fin (4*m-2) → F)) (x : Fin (4*m-2) → F),
      x +ᵥ (W:Set (Fin (4*m-2) → F)) ⊆ ↑(S+S) → finrank F W≤2 := by
    intro W x inside
    have inc : S+S ⊆ T+T := Finset.add_subset_add st st
    exact small W x (fun z hz => inc (inside hz))
  obtain ⟨A,count,_,out,cap⟩ := prescribed_marks S B non (sz.symm ▸ fits) avoid
  exact ⟨A,count.trans sz,out,cap⟩

theorem two_of_avoid {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] [DecidableEq V]
    (A : Finset V) (large : 3≤A.card)
    (small : ∀ (W : Submodule F V) (x : V), x +ᵥ (W:Set V) ⊆ ↑(A+A) → finrank F W≤2) :
    maxCosetDim F V (↑(A+A):Set V) = 2 := by
  obtain ⟨W,r,inside⟩ := Green51SparseBounds.plane_of_three A large
  have lo := (Green51LocalFlats.le_iff_coset (by decide : 0<2) (↑(A+A):Set V)).mpr
    ⟨W,0,r,by simpa only [zero_vadd] using (show (W:Set V) ⊆ ↑(A+A) from fun w hw => inside w hw)⟩
  apply le_antisymm _ lo
  by_contra! high
  obtain ⟨U,p,rank,sub⟩ := (Green51LocalFlats.le_iff_coset (by decide : 0<3) _).mp high
  exact (by decide : ¬3≤2) (rank ▸ small U p sub)

/-- Every nonempty pattern B on d bits occurs as the exact image of a family
attaining affine dimension two, at each label budget k of at least three. -/
theorem realize_pattern {d k : ℕ} (B : Finset (Fin d → F)) (non : B.Nonempty)
    (fits : B.card ≤ k) (large : 3 ≤ k) :
    let n := 4*Nat.clog 2 k-2+d
    ∃ (A : Finset (Fin n → F)) (P : (Fin n → F) →ₗ[F] (Fin d → F)), A.card=k ∧
      A.image P=B ∧ (A+A).image P=B+B ∧ maxCosetDim F (Fin n → F) (↑(A+A):Set _) = 2 := by
  let m := Nat.clog 2 k
  let v := 4*m-2
  let V := (Fin v → F) × (Fin d → F)
  let n := v+d
  have room : k≤2^m := Nat.le_pow_clog (by decide) k
  have bits : 2 ≤ m := by
    by_contra! low
    have upper := Nat.pow_le_pow_right (n:=2) (by decide) (show m ≤ 1 by omega)
    omega
  obtain ⟨C,cnt,out,cap⟩ := mark_in_cube B non fits bits room
  let E : V ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq _ _ (by
    change finrank F ((Fin v → F) × (Fin d → F)) = finrank F (Fin n → F)
    simp [Module.finrank_prod,n])
  let A := C.image E
  let P : (Fin n → F) →ₗ[F] (Fin d → F) := (LinearMap.snd F _ _).comp E.symm.toLinearMap
  have card : A.card=k := (card_image_of_injective C E.injective).trans cnt
  have marks : A.image P=B := by
    rw [show A.image P=C.image (P ∘ E) from image_image]
    simpa [P,Function.comp_def] using out
  have back : A.image E.symm=C := by simp [A,image_image,Function.comp_def]
  have small : ∀ (W : Submodule F (Fin n → F)) (x : Fin n → F), x +ᵥ (W:Set (Fin n → F)) ⊆ ↑(A+A) → finrank F W≤2 := by
    intro W x inside
    obtain ⟨rank,sub⟩ := project_flat _ E.symm.toLinearMap E.symm.injective.injOn W x inside
    change E.symm x +ᵥ (W.map E.symm.toLinearMap:Set V) ⊆ ↑((A+A).image E.symm) at sub
    rw [image_add,back] at sub
    exact rank ▸ cap _ _ sub
  exact ⟨A,P,card,marks,by rw [image_add,marks],two_of_avoid A (by omega) small⟩

end Green51QuotientLifts

#print axioms Green51QuotientLifts.mark_in_cube
#print axioms Green51QuotientLifts.two_of_avoid
#print axioms Green51QuotientLifts.realize_pattern
