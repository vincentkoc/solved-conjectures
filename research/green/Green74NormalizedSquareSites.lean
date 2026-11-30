import Green74SquareRootCap

/-! Affine chart normalization of a projectively separated family. -/

namespace Green74NormalizedSquareSites

open Green74SquareRootCap

variable {K F W ι : Type*} [Field K] [Field F] [Algebra K F] [AddCommGroup W] [Module K W]

/-- The affine coordinates remember each site, and their homogeneous lifts
are still square-root sites. -/
theorem normalize {t : F} (e : F ≃ₗ[K] K × W) (X : ι → F)
    (good : ∀ i, (e (X i)).1 ≠ 0) (site : ∀ i, Site K t (X i))
    (sep : ∀ i j, i ≠ j → ∀ c : K, X i ≠ c • X j) :
    ∃ y : ι → W, Function.Injective y ∧ ∀ i, Site K t (e.symm (1,y i)) := by
  let a (i : ι) := (e (X i)).1
  let v (i : ι) := (a i)⁻¹ • X i
  let y (i : ι) := (e (v i)).2
  have coord (i : ι) : e (v i) = (1,y i) := by
    apply Prod.ext
    · change (e ((a i)⁻¹ • X i)).1 = 1
      rw [map_smul]
      exact inv_mul_cancel₀ (good i)
    · rfl
  have back (i : ι) : e.symm (1,y i) = v i := by rw [← coord,e.symm_apply_apply]
  refine ⟨y,?_,fun i => ?_⟩
  · intro i j eq
    by_contra ij
    have same : v i = v j := e.injective (by rw [coord,coord,eq])
    have orig : X i = (a i * (a j)⁻¹) • X j := by
      rw [mul_smul,← show v j = (a j)⁻¹ • X j from rfl,← same]
      simp [v,smul_smul,good i, a]
    exact sep i j ij _ orig
  · rw [back]
    exact smul_site (inv_ne_zero (good i)) (site i)

/-- Distinct affine points lift to distinct projective points. -/
theorem separated (e : F ≃ₗ[K] K × W) (y : ι → W) (inj : Function.Injective y)
    (i j : ι) (h : i ≠ j) (c : K) :
    e.symm (1,y i) ≠ c • e.symm (1,y j) := by
  intro eq
  have z := congrArg e eq
  rw [map_smul,e.apply_symm_apply,e.apply_symm_apply] at z
  have one : c = 1 := by simpa using (congrArg Prod.fst z).symm
  rw [one,one_smul] at z
  exact h (inj (congrArg Prod.snd z))

end Green74NormalizedSquareSites

#print axioms Green74NormalizedSquareSites.normalize
#print axioms Green74NormalizedSquareSites.separated
