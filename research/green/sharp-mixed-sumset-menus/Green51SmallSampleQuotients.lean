import Green51ProjectionKernelStep
import Green51AdaptiveTemplateHyperplanes
import Green53AffineSetLabels

/-! # A quotient of prescribed dimension annihilating a small sample -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SharpMixedMenus
open scoped Classical
local notation "F" => ZMod 2

theorem extend_rank {n : ℕ} (W : Submodule F (Cube n)) (j : ℕ) (room : finrank F W+j≤n) :
    ∃ U : Submodule F (Cube n),W≤U ∧ finrank F U=finrank F W+j := by
  induction j with
  | zero => exact ⟨W,le_rfl,by simp⟩
  | succ j ih =>
    obtain ⟨U,sub,size⟩ := ih (by omega)
    have free : finrank F U<n := by rw [size];omega
    obtain ⟨Z,inc,_,dim⟩ := Green51QuotientCover.extend_one (n:=n) U free 0
    refine ⟨Z,sub.trans inc,?_⟩
    exact dim.trans (by rw [size];omega)

theorem quotient_killing {m l r : ℕ} (B : Finset (Cube (m+l) × Cube r)) (sz : B.card≤ m) :
    ∃ L : Cube (m+l) →ₗ[F] Cube l,Function.Surjective L ∧ ∀ x∈B,L x.1=0 := by
  classical
  let T := B.image Prod.fst
  let P := Submodule.span F (T : Set (Cube (m+l)))
  have low : finrank F P≤ m := (finrank_span_finset_le_card (R:=F) T).trans (card_image_le.trans sz)
  obtain ⟨U,sub,dim⟩ := extend_rank P (m-finrank F P) (by omega)
  let E : (Cube (m+l) ⧸ U) ≃ₗ[F] Cube l := LinearEquiv.ofFinrankEq _ _ (by
    have h : finrank F (Cube (m+l) ⧸ U)+finrank F U=m+l := by simpa [Cube] using U.finrank_quotient_add_finrank
    have d : finrank F (Cube l)=l := by simp [Cube]
    omega)
  refine ⟨E.toLinearMap.comp U.mkQ,E.surjective.comp U.mkQ_surjective,?_⟩
  intro x hx
  have mem := sub (Submodule.subset_span (mem_image_of_mem Prod.fst hx : x.1∈T))
  change E (Submodule.Quotient.mk x.1)=0
  rw [(Submodule.Quotient.mk_eq_zero U).mpr mem,map_zero]

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.extend_rank
#print axioms Green51SharpMixedMenus.quotient_killing
