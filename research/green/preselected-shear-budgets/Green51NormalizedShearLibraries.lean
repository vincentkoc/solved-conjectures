import Green51HereditaryShearCorrection

/-! # Prescribed libraries of normalized cubic shears and evaluation on surviving coordinates -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledCoverPaths
open scoped Classical

namespace Green51ShearLibraries

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def evaluation (S : Finset (K×K)) : K →ₗ[F] (S → F) :=
  LinearMap.pi (fun p => Algebra.traceForm F K p.val.1)

theorem evaluation_apply (S : Finset (K×K)) (b : K) (p : S) :
    evaluation S b p=Algebra.trace F K (b*p.val.1) := by
  change Algebra.trace F K (p.val.1*b)=_
  rw [mul_comm]

theorem binary_test (x y w : F) (h : x=w ↔ y=w) : x=y := by
  revert x y w
  decide

noncomputable def controls (S : Finset (K×K)) (U : Submodule F K) (w : F) : Prop :=
  ∀ a : Kˣ,∀ T ⊆ S,∃ b∈U,∀ p∈S,
    (Algebra.trace F K (b*p.1+p.2/(a:K))=w ↔ p∈T)

theorem controls_iff (S : Finset (K×K)) (U : Submodule F K) (w : F) :
    controls S U w ↔ ∀ f : S → F,∃ b∈U,evaluation S b=f := by
  classical
  constructor
  · intro good f
    let T := S.filter (fun p => ∃ j : S,j.val=p ∧ f j+Algebra.trace F K p.2=w)
    obtain ⟨b,hb,eq⟩ := good 1 T (filter_subset _ _)
    refine ⟨b,hb,funext (fun j => ?_)⟩
    have test : j.val∈T ↔ f j+Algebra.trace F K j.val.2=w := by
      constructor
      · intro h
        obtain ⟨k,hk,v⟩ := (mem_filter.mp h).2
        simpa only [show k=j from Subtype.ext hk] using v
      · intro h
        exact mem_filter.mpr ⟨j.property,j,rfl,h⟩
    have same := (eq j.val j.property).trans test
    rw [Units.val_one,div_one,map_add,←evaluation_apply S b j] at same
    exact add_right_cancel (binary_test _ _ w same)
  · intro onto a T _sub
    let f := fun p : S => (if p.val∈T then w else w+1)-Algebra.trace F K (p.val.2/(a:K))
    obtain ⟨b,mem,same⟩ := onto f
    refine ⟨b,mem,?_⟩
    intro p hp
    let j : S := ⟨p,hp⟩
    have label := congrFun same j
    rw [evaluation_apply] at label
    change Algebra.trace F K (b*p.1)=(if p∈T then w else w+1)-Algebra.trace F K (p.2/(a:K)) at label
    rw [map_add,label,sub_add_cancel]
    by_cases hit : p∈T <;> simp [hit]

end Green51ShearLibraries

#print axioms Green51ShearLibraries.evaluation
#print axioms Green51ShearLibraries.evaluation_apply
#print axioms Green51ShearLibraries.binary_test
#print axioms Green51ShearLibraries.controls
#print axioms Green51ShearLibraries.controls_iff
