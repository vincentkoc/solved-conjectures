import Green51LinearFibrePolynomials

/-! # A subset preserving all affine projection images in a bounded dimension -/

open scoped Pointwise

open Finset Submodule Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51PolynomialWitnesses

noncomputable def evaluationRank {n : ℕ} (k : ℕ) (D : Finset (𝔽₂ n)) :=
  Module.finrank F (Submodule.span F (column k '' (D : Set (𝔽₂ n))))

theorem representatives {n : ℕ} (k : ℕ) (D : Finset (𝔽₂ n)) :
    ∃ B ⊆ D,B.card ≤ evaluationRank k D ∧
      ∀ q : Columns n k →ₗ[F] F,(∀ x ∈ B,q (column k x) = 0) → ∀ x ∈ D,q (column k x) = 0 := by
  classical
  let X := column k '' (D : Set (𝔽₂ n))
  obtain ⟨v,hv,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F X
  choose u ud val using fun i => hv i
  let B := univ.image u
  have bd : B ⊆ D := by
    rintro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ud i
  refine ⟨B,bd,?_,?_⟩
  · simpa [B,evaluationRank,X] using (card_image_le (s := (univ : Finset (Fin (Module.finrank F (span F X))))) (f := u))
  intro q zero x xd
  have kernel : span F (Set.range v) ≤ q.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((val i) ▸ zero (u i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  rw [sp] at kernel
  exact LinearMap.mem_ker.mp (kernel (Submodule.subset_span (show column k x ∈ X from ⟨x,xd,rfl⟩)))

theorem same_images {n : ℕ} (k : ℕ) (D : Finset (𝔽₂ n)) :
    ∃ B ⊆ D,B.card ≤ evaluationRank k D ∧
      ∀ f : (𝔽₂ n) →ₗ[F] (Fin k → F), B.image f = D.image f := by
  classical
  obtain ⟨B,bd,size,test⟩ := representatives k D
  refine ⟨B,bd,size,fun f => le_antisymm (image_subset_image bd) ?_⟩
  rintro y h
  obtain ⟨x,xd,fx⟩ := mem_image.mp h
  by_contra missing
  have vanish (u : 𝔽₂ n) (ub : u ∈ B) : fibreForm f y (column k u) = 0 := by
    have ne : f u ≠ y := fun eq => missing (mem_image.mpr ⟨u,ub,eq⟩)
    simp [fibre_value,ne]
  have contradiction := test _ vanish x xd
  simp [fibre_value,fx] at contradiction

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.representatives
#print axioms Green51PolynomialWitnesses.same_images
