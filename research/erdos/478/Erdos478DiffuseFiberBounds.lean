import Erdos478BernoulliPairEnergy

open Set

namespace Erdos478.FiberLogSurvival

theorem lower_log_quadratic {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) :
    -(u^2) / (2*(1-u)) ≤ Real.log (1-u) + u := by
  apply compare_from_zero (f := fun x => -(x^2) / (2*(1-u)))
      (g := fun x => Real.log (1-x) + x) (f' := fun x => -x/(1-u))
      (g' := fun x => -x/(1-x)) hu
  · intro x _
    convert (((hasDerivAt_pow 2 x).neg).div_const (2*(1-u))) using 1 <;> first | rfl | (field_simp;ring)
  · intro x hx
    have hl : 0 < 1-x := by linarith [hx.2]
    have dd := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hl.ne').add (hasDerivAt_id x)
    convert dd using 1 <;> first | rfl | (simp only [Pi.sub_apply,id_eq];field_simp;ring)
  · intro x hx
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx.1 (by linarith) (by linarith [hx.2])
  · simp

theorem upper_log_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1+u) - u ≤ -(u^2) / (2*(1+u)) := by
  apply compare_from_zero (f := fun x => Real.log (1+x) - x)
      (g := fun x => -(x^2) / (2*(1+u))) (f' := fun x => -x/(1+x))
      (g' := fun x => -x/(1+u)) hu
  · intro x hx
    have hl : 0 < 1+x := by linarith [hx.1]
    have dd := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hl.ne').sub (hasDerivAt_id x)
    convert dd using 1 <;> first | rfl | (simp only [Pi.add_apply,id_eq];field_simp;ring)
  · intro x _
    convert (((hasDerivAt_pow 2 x).neg).div_const (2*(1+u))) using 1 <;> first | rfl | (field_simp;ring)
  · intro x hx
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx.1 (by linarith [hx.1]) (by linarith [hx.2])
  · simp

theorem quadratic_sandwich {ι : Type*} (I : Finset ι) (b : ι → ℕ) {A x : ℝ} (hA : 0 < A)
    (cap : ∀ i ∈ I, (b i : ℝ) ≤ A) (hx : 0 ≤ x) (h1 : x < 1) :
    Real.exp (-((pairMass I b : ℝ)*x^2)/(2*(1-x))) ≤ bernoulliFree I b x ∧
    bernoulliFree I b x ≤ Real.exp (-((pairMass I b : ℝ)*x^2)/(2*(1+A*x))) := by
  constructor
  · apply le_trans _ (bernoulli_lower I b hx h1)
    apply Real.exp_le_exp.mpr
    calc
      _ = (pairMass I b : ℝ) * (-(x^2)/(2*(1-x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower_log_quadratic hx h1) (Nat.cast_nonneg _)
  · apply le_trans (bernoulli_upper I b hA cap hx h1)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (pairMass I b : ℝ)/A^2 * (-((A*x)^2)/(2*(1+A*x))) :=
        mul_le_mul_of_nonneg_left (upper_log_quadratic (mul_nonneg hA.le hx)) (by positivity)
      _ = _ := by field_simp

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.quadratic_sandwich
