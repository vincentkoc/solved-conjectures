import Green35SemicircleFourierWitness

/-! A symmetric four-atom probability with the sharp first-four-mode maximum. -/

namespace Green35SemicircleExtremizer

open scoped NNReal ENNReal
open MeasureTheory Green35SemicircleFourierWitness Green35SemicircleDualPolynomial

noncomputable def outer : ℝ≥0 := ⟨Real.sqrt 3 / 6, by positivity⟩
noncomputable def inner : ℝ≥0 := ⟨1/2 - Real.sqrt 3 / 6, by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]⟩

noncomputable def pair (w : ℝ≥0) (z : ℝ) : Measure ℝ :=
  w • (Measure.dirac z + Measure.dirac (-z))

noncomputable def atoms : Measure ℝ :=
  pair outer (Real.pi/2) + pair inner (Real.pi/6)

theorem total_weight : outer + outer + (inner + inner) = 1 := by
  apply NNReal.eq
  change Real.sqrt 3/6 + Real.sqrt 3/6 + ((1/2-Real.sqrt 3/6)+(1/2-Real.sqrt 3/6)) = 1
  ring

instance probability : IsProbabilityMeasure atoms := by
  refine ⟨?_⟩
  simpa [atoms, pair, Measure.smul_apply, NNReal.smul_def, mul_add]
    using congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) total_weight

theorem semicircle : ∀ᵐ θ ∂atoms, 0 ≤ Real.cos θ := by
  apply ae_iff.mpr
  simp [atoms,pair,Measure.add_apply,Measure.smul_apply]
  exact Or.inr (by positivity)

private theorem pair_coefficient (w : ℝ≥0) (z t : ℝ) :
    charFun (pair w z) t = ((2*(w:ℝ)*Real.cos (t*z) : ℝ):ℂ) := by
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((t:ℂ) * (x:ℂ) * Complex.I) ∂(w • _)) = _
  rw [integral_smul_nnreal_measure, integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac]
  change (w:ℂ) * _ = _
  push_cast
  simp only [mul_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem coefficient (k : ℕ) : charFun atoms (k:ℝ) =
    (((2*(outer:ℝ)*Real.cos (k*(Real.pi/2)) +
      2*(inner:ℝ)*Real.cos (k*(Real.pi/6))) : ℝ):ℂ) := by
  have hi (w : ℝ≥0) (z : ℝ) : IsFiniteMeasure (pair w z) := by unfold pair; infer_instance
  have hsum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
      charFun (μ+ν) t = charFun μ t + charFun ν t := by
    simp only [charFun_apply_real, ← Complex.ofReal_mul]
    exact integral_add_measure (character_integrable μ t) (character_integrable ν t)
  let := hi outer (Real.pi/2)
  let := hi inner (Real.pi/6)
  rw [atoms, hsum, pair_coefficient, pair_coefficient, Complex.ofReal_add]

theorem bias_value : bias = (Real.sqrt 3 - 1)/2 := by
  unfold bias
  have h : 0 < 1 + Real.sqrt 3 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem profile (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    charFun atoms (k:ℝ) = ((if k=2 then -bias else if k=3 then 0 else bias : ℝ):ℂ) := by
  rw [coefficient]
  congr 1
  have ho : (outer:ℝ) = Real.sqrt 3/6 := rfl
  have hi : (inner:ℝ) = 1/2-Real.sqrt 3/6 := rfl
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [ho,hi,bias_value]
  fin_cases hk
  · norm_num [Real.cos_pi_div_six]
    nlinarith
  · norm_num [show 2*(Real.pi/2)=Real.pi by ring,
      show 2*(Real.pi/6)=Real.pi/3 by ring,Real.cos_pi_div_three]
    ring
  · norm_num [show 3*(Real.pi/2)=Real.pi+Real.pi/2 by ring,
      show 3*(Real.pi/6)=Real.pi/2 by ring, Real.cos_add]
  · norm_num [show 4*(Real.pi/2)=2*Real.pi by ring,
      show 4*(Real.pi/6)=Real.pi-Real.pi/3 by ring, Real.cos_sub, Real.cos_pi_div_three]
    ring

theorem sharp (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    ‖charFun atoms (k:ℝ)‖ ≤ bias := by
  rw [profile k hk, Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_pos positive, positive.le]

end Green35SemicircleExtremizer
