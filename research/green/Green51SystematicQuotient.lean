import Green51PairedQuotientRows
import Green51PrescribedImage

/-! # Attaining the binary quotient ceiling with a systematic projected BCH curve -/

open Finset Module Green51BCH Green51BCHCompression
open scoped Classical Pointwise

namespace Green51QuotientLifts
local notation "F" => ZMod 2

/-- Keep the field parameter as a systematic coordinate. Only one vector
of dimension m−1 is needed to make the mixed sums cover both target axes. -/
theorem efficient_axes (m : ℕ) (bits : 3 ≤ m) :
    ∃ (A : Finset (Fin (5*m-3) → F)) (P : (Fin (5*m-3) → F) →ₗ[F] (Fin (2*m-2) → F)),
      A.card=2^m ∧ (A+A).image P=univ ∧
      maxCosetDim F (Fin (5*m-3) → F) (↑(A+A):Set _) = 2 := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have dim : finrank F K=m := GaloisField.finrank 2 (by omega)
  have fieldSize : Fintype.card K=2^m := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega)
  obtain ⟨j,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (Fin 2 → F) ≤ finrank F K by simp [dim]; omega)
  let U := j.range
  have two : finrank F U=2 := by simpa using j.finrank_range_of_inj inj
  let H := K ⧸ U
  let L := U.mkQ
  have small : finrank F L.ker≤2 := by
    have sub : L.ker ≤ U := fun _ hx => (Submodule.Quotient.mk_eq_zero U).mp hx
    exact (Submodule.finrank_mono sub).trans two.le
  have rest := U.finrank_quotient_add_finrank
  rw [two,dim] at rest
  let V := Space K × H
  let Z := Fin (m-1) → F
  let S : Finset V := univ.image (lifted L)
  have injects : Function.Injective (lifted L) := fun _ _ h => congrArg (fun v : V => v.1.1) h
  have count : S.card=2^m := (card_image_of_injective _ injects).trans (card_univ.trans fieldSize)
  have cap (W : Submodule F V) (x : V) (inside : x +ᵥ (W:Set V) ⊆ ↑(S+S)) : finrank F W≤2 := by
    apply excludes_three L small x W
    simpa [S] using inside
  let E : K ≃ₗ[F] F×Z := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Z,Module.finrank_prod,Module.finrank_self,finrank_fin_fun,dim]
    omega)
  let Q : V →ₗ[F] F×Z := E.toLinearMap.comp ((LinearMap.fst F K (K×K)).comp (LinearMap.fst F (Space K) H))
  have onto : S.image Q=univ := eq_univ_of_forall (fun y => mem_image.mpr
    ⟨lifted L (E.symm y),mem_image_of_mem _ (mem_univ _),E.apply_symm_apply y⟩)
  obtain ⟨C,P,sz,out,avoid⟩ := paired_rows S Q onto cap
  let D : (V×Z) ≃ₗ[F] (Fin (5*m-3) → F) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [V,H,Z,Space,Module.finrank_prod,finrank_fin_fun,dim]
    omega)
  let J : (Z×Z) ≃ₗ[F] (Fin (2*m-2) → F) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Z,Module.finrank_prod,finrank_fin_fun]
    omega)
  let A := C.image D
  let R := J.toLinearMap.comp (P.comp D.symm.toLinearMap)
  have size : A.card=2^m := (card_image_of_injective _ D.injective).trans (sz.trans count)
  have back : A.image D.symm=C := by simp [A,image_image,Function.comp_def]
  have cover : (A+A).image R=univ := by
    rw [show (A+A).image R=(((A+A).image D.symm).image P).image J by rw [image_image,image_image];rfl]
    rw [image_add,back,out]
    exact image_univ_of_surjective J.surjective
  have large : 3≤A.card := size ▸ (show 3≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) bits)
  refine ⟨A,R,size,cover,two_of_avoid A large ?_⟩
  intro W x inside
  obtain ⟨rank,sub⟩ := project_flat _ D.symm.toLinearMap D.symm.injective.injOn W x inside
  change D.symm x +ᵥ (W.map D.symm.toLinearMap:Set (V×Z)) ⊆ ↑((A+A).image D.symm) at sub
  rw [image_add,back] at sub
  exact rank ▸ avoid _ _ sub

end Green51QuotientLifts

#print axioms Green51QuotientLifts.efficient_axes
