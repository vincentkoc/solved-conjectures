import Green51NormalizedShearLibraries
import Green51AnchoredRankCriterion

/-! # Matrix criterion for all prescribed corrections from the span of a fixed family -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledCoverPaths
open scoped Classical

namespace Green51ShearLibraries

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def listed (S : Finset (K×K)) : K →ₗ[F] (Fin S.card → F) :=
  LinearMap.pi (fun i => Algebra.traceForm F K (listing S i).1)

theorem listed_apply (S : Finset (K×K)) (b : K) (i : Fin S.card) :
    listed S b i=evaluation S b (labelEquiv S i) := rfl

theorem image_criterion (S : Finset (K×K)) (U : Submodule F K) (w : F) :
    controls S U w ↔ U.map (listed S)=⊤ := by
  rw [controls_iff,Submodule.eq_top_iff']
  constructor
  · intro h f
    obtain ⟨b,mem,eq⟩ := h (f ∘ (labelEquiv S).symm)
    exact ⟨b,mem,funext (fun i => by rw [listed_apply,eq];simp)⟩
  · intro h f
    obtain ⟨b,mem,eq⟩ := h (f ∘ labelEquiv S)
    refine ⟨b,mem,funext fun p => ?_⟩
    obtain ⟨i,rfl⟩ := (labelEquiv S).surjective p
    exact congrFun eq i

noncomputable def shearMatrix {t : ℕ} (S : Finset (K×K)) (B : Fin t → K) :
    Matrix (Fin t) (Fin S.card) F := fun j => listed S (B j)

noncomputable def library {t : ℕ} (B : Fin t → K) : Submodule F K := Submodule.span F (Set.range B)

theorem columns_criterion {t : ℕ} (S : Finset (K×K)) (B : Fin t → K) (w : F) :
    controls S (library B) w ↔ LinearIndependent F (shearMatrix S B).col := by
  rw [image_criterion,Green51ConditionalPlaneRanks.columns_iff,library,Submodule.map_span]
  have same : (listed S) '' Set.range B = Set.range (shearMatrix S B).row := by
    ext y
    constructor
    · rintro ⟨a,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨B j,⟨j,rfl⟩,rfl⟩
  rw [same]

theorem library_lower {t : ℕ} (S : Finset (K×K)) (B : Fin t → K) (w : F)
    (good : controls S (library B) w) : S.card≤t := by
  have lin := (columns_criterion S B w).mp good
  simpa only [Fintype.card_fin,Module.finrank_fin_fun] using lin.fintype_card_le_finrank

end Green51ShearLibraries

#print axioms Green51ShearLibraries.listed
#print axioms Green51ShearLibraries.listed_apply
#print axioms Green51ShearLibraries.image_criterion
#print axioms Green51ShearLibraries.shearMatrix
#print axioms Green51ShearLibraries.library
#print axioms Green51ShearLibraries.columns_criterion
#print axioms Green51ShearLibraries.library_lower
