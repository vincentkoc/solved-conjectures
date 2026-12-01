import Green69ProjectedCubicCapacity

/-! Degree-one interpolation detects original grid collinearity after planar projection. -/
namespace Green69ProjectionRankReflection
open MvPolynomial Module Finset Green69GridAffineCapacity Green69PlaneDegreeDimension
open Green69CubicEvaluationFrame Green69ProjectedCubicCapacity

theorem reflects_line {m r : ℕ} (g : Space r →ₗ[ℝ] Point)
    (good : ∀ v : Fin (Count 1) → Grid m r, LinearIndependent ℝ (lift ∘ v) →
      (sampleMatrix 1 (fun i => g (lift (v i)))).det ≠ 0)
    (T : Finset (Grid m r)) (col : Collinear ℝ ((T.image (fun x => pairPoint (g (lift x)))) : Set (ℝ × ℝ))) :
    Collinear ℝ (lift '' (T : Set (Grid m r))) := by
  classical
  rcases T.eq_empty_or_nonempty with ht|⟨x,hx⟩
  · simpa [ht] using (collinear_empty ℝ (Space r) : Collinear ℝ (∅ : Set (Space r)))
  let U := lift '' (T : Set (Grid m r))
  let W := Submodule.span ℝ U
  obtain ⟨F,nz,deg,zero⟩ := line_equation col
  have rank : finrank ℝ W ≤ 2 := rank_of_vanishing (t:=1) g degree_one good T F nz deg fun t ht => by
    simpa only [vector_pair] using zero _ (mem_image_of_mem (fun u => pairPoint (g (lift u))) ht)
  let c : Space r →ₗ[ℝ] ℝ := LinearMap.proj none
  let V := W ⊓ c.ker
  have drop : V < W := inf_lt_left.mpr fun sub => by
    have bad : (1:ℝ)=0 := LinearMap.mem_ker.mp (sub (Submodule.subset_span (show lift x∈U from ⟨x,hx,rfl⟩)))
    exact one_ne_zero bad
  have sub : vectorSpan ℝ U ≤ V := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨W.sub_mem (Submodule.subset_span ⟨a,ha,rfl⟩) (Submodule.subset_span ⟨b,hb,rfl⟩),
      LinearMap.mem_ker.mpr (sub_self (1:ℝ))⟩
  apply collinear_iff_finrank_le_one.mpr
  have h₁ : finrank ℝ (vectorSpan ℝ U) ≤ finrank ℝ V := Submodule.finrank_mono sub
  have h₂ : finrank ℝ V < finrank ℝ W := Submodule.finrank_lt_finrank_of_lt drop
  change finrank ℝ (vectorSpan ℝ U) ≤ 1
  omega

#print axioms Green69ProjectionRankReflection.reflects_line
end Green69ProjectionRankReflection
