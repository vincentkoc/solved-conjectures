import Green51RootCardTransport

/-! # Preserving root-fibre sizes under changes of binary coordinates -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51HyperplaneRoots
open Green51ExceptionalRoots
open scoped Classical Pointwise

def Occurs (V : Type*) [AddCommGroup V] [DecidableEq V] [Fintype V] (c d : ℕ) : Prop :=
  ∃ (B : Finset V) (u : V) (A : Finset (ZMod 2 × V)),
    u≠0 ∧ B+B=univ.erase u ∧ A+A=modified B ∧ (rows A 0).card=c ∧ (rows A 1).card=d ∧ A.card<B.card+1

variable {V K : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

omit [Module (ZMod 2) V] [Module (ZMod 2) K] in
theorem rows_image (e : V ≃+ K) (A : Finset (ZMod 2 × V)) (b : ZMod 2) :
    rows (A.image ((AddEquiv.refl (ZMod 2)).prodCongr e)) b = (rows A b).image e := by
  ext v
  obtain ⟨x,rfl⟩ := e.surjective v
  rw [image_member]
  change (e x ∈ (univ : Finset K).filter _) ↔ _
  simp only [rows,mem_filter,mem_univ,true_and]
  exact image_member ((AddEquiv.refl (ZMod 2)).prodCongr e) A (b,x)

theorem occurs_transport (e : V ≃+ K) {c d : ℕ} (h : Occurs V c d) : Occurs K c d := by
  obtain ⟨B,u,A,nz,hole,root,small,large,less⟩ := h
  let g := (AddEquiv.refl (ZMod 2)).prodCongr e
  refine ⟨B.image e,e u,A.image g,e.map_ne_zero_iff.mpr nz,?_,?_,?_,?_,?_⟩
  · rw [←image_add,hole,image_erase e.injective,image_univ_of_surjective e.surjective]
  · rw [←image_add,root]; exact image_root_slab e B
  · rw [rows_image,card_image_of_injective _ e.injective,small]
  · rw [rows_image,card_image_of_injective _ e.injective,large]
  · simpa only [card_image_of_injective _ g.injective,card_image_of_injective _ e.injective] using less

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.Occurs
#print axioms Green51PossibleRootFibres.rows_image
#print axioms Green51PossibleRootFibres.occurs_transport
