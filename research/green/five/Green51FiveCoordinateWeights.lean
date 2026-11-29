import Green51FiveColumnNormalForm
import Green51RelationMinimumWeight

/-! # Coordinate weights after identifying the relation dual -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51DirectionColumns Green51BooleanTable
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] {I:Type*} [Fintype I]

theorem test_weight (v:I → G) (inj:Function.Injective v) (nz:∀ i,v i≠0)
    (L:Module.Dual F (matrix v).ker ≃ₗ[F] V) (ci:Function.Injective (col v))
    (p:V →ₗ[F] F) (active:∃ j,p (L (col v j))=1) :
    3≤((univ.image (fun j => L (col v j))).filter (fun z => p z=1)).card := by
  classical
  let w := fun j => L (col v j)
  let φ := p.comp L.toLinearMap
  obtain ⟨x,hx⟩ := (Module.evalEquiv F (matrix v).ker).surjective φ
  have val (i:I) : x.val i=p (w i) := LinearMap.congr_fun hx (col v i)
  have ne : x≠0 := by
    intro eq
    obtain ⟨i,one⟩ := active
    have bad := (val i).trans one
    rw [eq] at bad
    exact zero_ne_one bad
  let T := univ.filter (fun i => x.val i=1)
  have eq : (univ.image w).filter (fun z => p z=1)=T.image w := by
    ext z
    constructor
    · intro h
      obtain ⟨mem,hit⟩ := mem_filter.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(val i).trans hit⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(val i).symm.trans (mem_filter.mp hi).2⟩
  change 3≤((univ.image w).filter _).card
  have injw : Function.Injective w := L.injective.comp ci
  rw [eq,card_image_of_injective _ injw]
  exact relation_weight v inj nz x ne

theorem chart_rows (v:I → G) (inj:Function.Injective v) (nz:∀ i,v i≠0)
    (L:Module.Dual F (matrix v).ker ≃ₗ[F] V) (ci:Function.Injective (col v))
    (anchors:∀ i,∃ j,L (col v j)=unit i) :
    ValidRows (univ.image (fun j => L (col v j))) := by
  constructor
  · intro i
    apply test_weight v inj nz L ci (LinearMap.proj i)
    obtain ⟨j,hj⟩ := anchors i
    exact ⟨j,by simp [hj,unit]⟩
  · intro i j ne
    let p : V →ₗ[F] F := (LinearMap.proj i : V →ₗ[F] F)+(LinearMap.proj j : V →ₗ[F] F)
    have bits : ∀ x y:F,x+y=1 ↔ x≠y := by decide
    have eq (z:V) : p z=1 ↔ z i≠z j := bits _ _
    simp_rw [←eq]
    apply test_weight v inj nz L ci p
    obtain ⟨k,hk⟩ := anchors i
    exact ⟨k,by simp [hk,p,unit,ne,Ne.symm ne]⟩
end Green51FiveColumns

#print axioms Green51FiveColumns.test_weight
#print axioms Green51FiveColumns.chart_rows
