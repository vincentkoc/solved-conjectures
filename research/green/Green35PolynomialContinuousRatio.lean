import Green35PolynomialRatio

/-! Identification of the continuous comparison constant with the homogeneous norm ratio. -/
namespace Green35Polynomial
open MeasureTheory
open scoped ENNReal Convolution

/-- Schinzel–Schmidt's continuous ratios for nonzero nonnegative `L¹` functions on `[0,1]`. -/
def continuumRatios : Set ℝ≥0∞ := {r | ∃ g : ℝ → ℝ, Integrable g ∧ (∀ t, 0 ≤ g t) ∧
  Function.support g ⊆ Set.Icc 0 1 ∧ 0 < ∫ t, g t ∧
  r = eLpNorm (g ⋆ g) 1 / eLpNorm (g ⋆ g) ⊤}

private theorem integral_norm {g : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ t, 0 ≤ g t) :
    eLpNorm (g ⋆ g) 1 = ENNReal.ofReal ((∫ t, g t)^2) := by
  have pos (x : ℝ) : 0 ≤ (g ⋆ g) x := by
    change 0 ≤ ∫ t, g t * g (x-t)
    exact integral_nonneg fun t => mul_nonneg (hg0 _) (hg0 _)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (pos _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable_convolution _ hg)
    (Filter.Eventually.of_forall pos), integral_convolution]
  · congr 1;rw [pow_two];rfl
  · exact hg
  · exact hg

private theorem rescale (g : ℝ → ℝ) (r : ℝ) :
    let f (t : ℝ) := r*g t
    eLpNorm (f ⋆ f) ⊤ = ENNReal.ofReal (r^2) * eLpNorm (g ⋆ g) ⊤ := by
  dsimp only
  have eq : ((fun t => r*g t) ⋆ (fun t => r*g t)) = r^2 • (g ⋆ g) := by
    funext x
    change (∫ t, (r*g t)*(r*g (x-t))) = r^2*∫ t, g t*g (x-t)
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  rw [eq,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg r)]

/-- The reciprocal of Green's unit-mass infimum equals the full norm-ratio
supremum, including test functions with unbounded essential supremum. -/
theorem B_eq_supremum : ENNReal.ofReal B = sSup continuumRatios := by
  have fin : Green35.c ⊤ ≠ ⊤ := by rw [Green35Window.green_eq_half];exact ENNReal.ofReal_ne_top
  change ENNReal.ofReal (Green35.c ⊤).toReal⁻¹ = _
  rw [ENNReal.ofReal_inv_of_pos green_positive,ENNReal.ofReal_toReal fin]
  apply le_antisymm
  · unfold Green35.c
    rw [ENNReal.inv_sInf]
    apply iSup_le;intro a
    apply iSup_le
    rintro ⟨f,hf,rfl⟩
    apply le_sSup
    refine ⟨f,hf.1,hf.2.1,hf.2.2.1,by rw [hf.2.2.2];norm_num,?_⟩
    rw [integral_norm hf.1 hf.2.1,hf.2.2.2];simp
  · apply sSup_le
    rintro _ ⟨g,hg,hg0,supp,mp,rfl⟩
    let m := ∫ t, g t
    have p : 0 < m := mp
    let f (t : ℝ) := m⁻¹*g t
    have dens : Green35.IsUnitIntervalDensity f := by
      refine ⟨hg.const_mul _,fun t => mul_nonneg (inv_nonneg.mpr p.le) (hg0 t),?_,?_⟩
      · intro t ht;apply supp;intro z;apply ht;change m⁻¹*g t=0;rw [z,mul_zero]
      · change (∫ t, m⁻¹*g t) = 1
        rw [integral_const_mul];exact inv_mul_cancel₀ p.ne'
    have up : Green35.c ⊤ ≤ eLpNorm (f ⋆ f) ⊤ := sInf_le ⟨f,dens,rfl⟩
    have norm := rescale g m⁻¹
    change eLpNorm (f ⋆ f) ⊤ = _ at norm
    rw [norm] at up
    have order := ENNReal.inv_le_inv.mpr up
    have rp : 0 < m⁻¹^2 := sq_pos_of_pos (inv_pos.mpr p)
    rw [ENNReal.mul_inv (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr rp)))
      (Or.inl ENNReal.ofReal_ne_top),← ENNReal.ofReal_inv_of_pos rp] at order
    rw [integral_norm hg hg0,div_eq_mul_inv]
    simpa [m] using order

#print axioms continuumRatios
#print axioms B_eq_supremum
end Green35Polynomial
