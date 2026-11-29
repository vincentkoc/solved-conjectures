import Green51OddAffineParameters

/-! # Coordinate incidences on all odd binary relations -/

namespace Green51AffineRows
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def supportOn (S:Finset ι) (x:ι → Bit) := S.filter (fun i => x i=1)
noncomputable def readOn (K:Submodule Bit (ι → Bit)) (S:Finset ι) : K →ₗ[Bit] Bit :=
  (∑ i∈S,(LinearMap.proj i:(ι → Bit) →ₗ[Bit] Bit)).comp K.subtype

theorem eval_card (K:Submodule Bit (ι → Bit)) (S:Finset ι) (x:K) :
    readOn K S x=((supportOn S x.val).card:Bit) := by
  classical
  change (∑ i∈S,(LinearMap.proj i:(ι → Bit) →ₗ[Bit] Bit)) x.val=_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.proj_apply]
  calc
    _ = ∑ i∈S,if x.val i=1 then (1:Bit) else 0 := by
      apply sum_congr rfl
      intro i _
      rcases (show ∀ a:Bit,a=0 ∨ a=1 by decide) (x.val i) with h|h <;> simp [h]
    _ = _ := by rw [←sum_filter];simp [supportOn]

theorem row_chart (K:Submodule Bit (ι → Bit)) (dim:Module.finrank Bit K≤4)
    (u:K) (odd:readOn K univ u=1) :
    ∃ v:ι → Col, (∀ r,∃ x:K,readOn K univ x=1 ∧ ∀ i,hit (v i) r=decide (x.val i=1)) ∧
      ∀ x:K,readOn K univ x=1 → ∃ r,∀ i,hit (v i) r=decide (x.val i=1) := by
  obtain ⟨f,inside,onto⟩ := affine_slice dim (readOn K univ) u odd
  let col (i:ι) := (LinearMap.proj i:(ι → Bit) →ₗ[Bit] Bit).comp K.subtype
  have choice (i:ι) := plane_of_linear (col i u) ((col i).comp f)
  choose v h using choice
  have atRow (r:Row) (i:ι) : hit (v i) r=decide ((u+f (bits r)).val i=1) := h i r
  refine ⟨v,fun r => ⟨_,inside (bits r),atRow r⟩,fun x hx => ?_⟩
  obtain ⟨r,eq⟩ := onto x hx
  exact ⟨r,eq ▸ atRow r⟩

theorem from_odd_fibre {V:Type*} [AddCommGroup V] [Module Bit V] (p a:V →ₗ[Bit] Bit)
    (u:V) (hu:p u=1) (agree:∀ x,p x=1 → a x=1) : ∀ x,a x=p x := by
  intro x
  rcases (show ∀ b:Bit,b=0 ∨ b=1 by decide) (p x) with hz|ho
  · have e := agree (x+u) (by rw [map_add,hz,hu,zero_add])
    rw [map_add,agree u hu] at e
    have z : a x=0 := add_right_cancel (show a x+1=0+1 by simpa using e)
    exact z.trans hz.symm
  · exact (agree x ho).trans ho.symm
end Green51AffineRows

#print axioms Green51AffineRows.supportOn
#print axioms Green51AffineRows.readOn
#print axioms Green51AffineRows.eval_card
#print axioms Green51AffineRows.row_chart
#print axioms Green51AffineRows.from_odd_fibre
