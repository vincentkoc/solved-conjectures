import Green53LocalParityRows
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Sparse binary shears differ in many independent rows from every coordinate permutation -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

def shearWord (x : J × Bool → F) (p : J × Bool) : F :=
  if p.2 then x p else x (p.1,false)+x (p.1,true)

def shear : (J × Bool → F) ≃ₗ[F] (J × Bool → F) where
  toFun := shearWord
  invFun := shearWord
  left_inv x := by funext p; rcases p with ⟨j,b⟩; cases b <;> simp [shearWord,add_assoc,ZModModule.add_self]
  right_inv x := by funext p; rcases p with ⟨j,b⟩; cases b <;> simp [shearWord,add_assoc,ZModModule.add_self]
  map_add' x y := by funext p; rcases p with ⟨j,b⟩; cases b <;> simp [shearWord,add_add_add_comm]
  map_smul' r x := by funext p; rcases p with ⟨j,b⟩; cases b <;> simp [shearWord,smul_add,mul_add]

theorem shear_support (j : J) (b : Bool) :
    rowSupport (shear (J:=J)) (j,b) = if b then {(j,true)} else {(j,false),(j,true)} := by
  classical
  ext ⟨a,t⟩
  by_cases eq:a=j
  · subst a
    cases b <;> cases t <;> simp [rowSupport,shear,shearWord,Pi.single_apply]
  · cases b <;> cases t <;> simp [rowSupport,shear,shearWord,Pi.single_apply,eq,Ne.symm eq]

noncomputable def shear_row (π : Equiv.Perm (J×Bool)) (j : J) : (J×Bool → F) →ₗ[F] F :=
  LinearMap.proj (R:=F) (φ:=fun _ : J×Bool => F) (j,false)+
    LinearMap.proj (R:=F) (φ:=fun _ : J×Bool => F) (j,true)-
    LinearMap.proj (R:=F) (φ:=fun _ : J×Bool => F) (π (j,false))

theorem shear_independent (π : Equiv.Perm (J×Bool)) : LinearIndependent F (shear_row π) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c zero i
  by_contra hi
  let U := univ.filter fun j => c j≠0
  have pos : 0<U.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let f (j : J) := π (j,false)
  have gap : (U.image f).card < (U ×ˢ (univ : Finset Bool)).card := by
    rw [card_product,card_univ,Fintype.card_bool]
    exact card_image_le.trans_lt (by omega)
  obtain ⟨⟨a,b⟩,ha,away⟩ := exists_mem_notMem_of_card_lt_card gap
  have active := (mem_filter.mp (mem_product.mp ha).1).2
  let x : J×Bool → F := Pi.single (a,b) 1
  have van (j:J) : c j*x (π (j,false))=0 := by
    by_cases h : f j=(a,b)
    · have cj : c j=0 := by
        by_contra! non
        exact away (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,non⟩,h⟩)
      simp [cj]
    · simp [x,Pi.single_apply,show π (j,false)≠(a,b) from h,show (a,b)≠π (j,false) from Ne.symm h]
  have pick : (∑ j, c j*(x (j,false)+x (j,true)))=c a := by
    cases b <;> simp [x,Pi.single_apply,mul_ite]
  have ev := LinearMap.congr_fun zero x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,shear_row,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.proj_apply,mul_sub,van,sub_zero,LinearMap.zero_apply] at ev
  exact active (pick ▸ ev)
/-- The difference from any coordinate permutation has at least half the ambient
rank, even though each shear reading uses at most two input coordinates. -/
theorem shear_codimension (π : Equiv.Perm (J×Bool)) (W : Submodule F (J×Bool → F))
    (agree : ∀ x∈W, ∀ j, shear x j = x (π j)) :
    Fintype.card J ≤ Module.finrank F ((J×Bool → F) ⧸ W) := by
  classical
  let forms (j:J) : W.dualAnnihilator := ⟨shear_row π j,by
    apply (W.mem_dualAnnihilator _).2
    intro x hx
    have h := agree x hx (j,false)
    change x (j,false)+x (j,true)-x (π (j,false))=0
    exact sub_eq_zero.mpr h⟩
  have lin : LinearIndependent F forms :=
    LinearIndependent.of_comp W.dualAnnihilator.subtype (shear_independent π)
  have cards := lin.fintype_card_le_finrank
  have annih := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have dims := W.finrank_quotient_add_finrank
  omega
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.shearWord
#print axioms Green53SparseFrameReadings.shear
#print axioms Green53SparseFrameReadings.shear_support
#print axioms Green53SparseFrameReadings.shear_row
#print axioms Green53SparseFrameReadings.shear_independent
#print axioms Green53SparseFrameReadings.shear_codimension
