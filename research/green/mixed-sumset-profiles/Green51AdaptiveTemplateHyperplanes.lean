import Green51LinearSignOrthogonality
import Green51BinarySubsampleCells
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A linear character annihilating any prescribed sample -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51CrossSumProfiles
open scoped Classical
local notation "F" => ZMod 2

noncomputable def zero_set {d : ℕ} (f : Dual F (Cube d)) := (univ : Finset (Cube d)).filter (fun x => f x=0)

theorem zero_card {b : ℕ} {f : Dual F (Cube (b+1))} (nz : f≠0) : (zero_set f).card=2^b := by
  classical
  let e : f.ker ≃ ↥(zero_set f) := {
    toFun := fun x => ⟨x.val,mem_filter.mpr ⟨mem_univ _,LinearMap.mem_ker.mp x.property⟩⟩
    invFun := fun x => ⟨x.val,LinearMap.mem_ker.mpr (mem_filter.mp x.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have dim' : finrank F f.ker=b := by simpa [Cube] using dim
  calc _ = Fintype.card f.ker := by rw [Fintype.card_congr e,Fintype.card_coe]
       _ = _ := by simpa [dim'] using Module.card_eq_pow_finrank (K:=F) (V:=f.ker)

theorem annihilate_sample {b r : ℕ} (B : Finset (Cube (b+1) × Cube r)) (sz : B.card≤b) :
    ∃ f : Dual F (Cube (b+1)),f≠0 ∧ ∀ x∈B,f x.1=0 := by
  classical
  let T := B.image Prod.fst
  let P := Submodule.span F (T : Set (Cube (b+1)))
  have small : finrank F P≤b := (finrank_span_finset_le_card (R:=F) T).trans (card_image_le.trans sz)
  have proper : P<⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    rw [top,finrank_top] at small
    have eq : finrank F (Cube (b+1))=b+1 := by simp [Cube]
    omega
  obtain ⟨f,nz,vanish⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top proper inferInstance
  refine ⟨f,nz,fun x hx => ?_⟩
  have h : f x.1 ∈ P.map f := ⟨x.1,Submodule.subset_span (mem_image_of_mem Prod.fst hx : x.1∈T),rfl⟩
  rw [vanish] at h
  exact (Submodule.mem_bot F).mp h

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.zero_set
#print axioms Green51CrossSumProfiles.zero_card
#print axioms Green51CrossSumProfiles.annihilate_sample
