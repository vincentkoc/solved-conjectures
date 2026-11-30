import Erdos478PoissonTailCap
import Mathlib.MeasureTheory.Integral.Pi

/-! The comparison law is the actual product of the unit-rate Poisson measures. -/

namespace Erdos478.JointPoisson
open ProbabilityTheory MeasureTheory Filter Finset
open scoped Classical

abbrev Counts (n : ℕ) := Fin n → ℕ

noncomputable def productLaw (n : ℕ) : Measure (Counts n) :=
  Measure.pi fun _ : Fin n ↦ poissonMeasure 1

noncomputable def productMean {n : ℕ} (F : Counts n → ℝ) : ℝ := ∫ h, F h ∂productLaw n

theorem product_zero (F : Counts 0 → ℝ) : productMean F = F Fin.elim0 := by
  have he : F = fun _ ↦ F Fin.elim0 := funext fun h ↦ congrArg F (Subsingleton.elim h _)
  rw [productMean,he,productLaw,integral_const]
  simp

theorem product_succ {n : ℕ} (F : Counts (n+1) → ℝ) (hf : ∀ x, 0≤F x ∧ F x≤1) :
    productMean F = productMean (fun a : Counts n ↦ step (fun b ↦ F (Fin.snoc a b))) := by
  let μ := poissonMeasure 1
  let J (z : ℕ × Counts n) := F (Fin.snoc z.2 z.1)
  have hb : Integrable J (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
    apply Integrable.of_bound (measurable_of_countable J).aestronglyMeasurable 1
    exact Eventually.of_forall fun z ↦ by simpa only [J,Real.norm_eq_abs,abs_of_nonneg (hf _).1] using (hf (Fin.snoc z.2 z.1)).2
  unfold productMean productLaw
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)).symm).integral_comp' F]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_last']
  rw [integral_prod_symm J hb]
  congr 1
  funext a
  simpa only [J,μ,step,mass,NNReal.coe_one,one_pow,mul_one,smul_eq_mul] using
    integral_poissonMeasure 1 (fun b ↦ F (Fin.snoc a b))

theorem product_event {n : ℕ} (S : Set (Counts n)) :
    productMean (fun a ↦ if a∈S then 1 else 0) = (productLaw n).real S := by
  change ∫ a, (if a∈S then (1:ℝ) else 0) ∂productLaw n = _
  have hm : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable S)
  simpa only [Set.indicator_apply,Pi.one_apply] using (integral_indicator_one (μ:=productLaw n) hm)

#print axioms product_zero
#print axioms product_succ
#print axioms product_event
end Erdos478.JointPoisson
