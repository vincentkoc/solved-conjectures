import Erdos478IndependentCountHistory
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! Projecting the comparison process onto the total number of collision endpoints. -/

namespace Erdos478.JointPoisson
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical

def total {n : ℕ} (a : Counts n) := ∑ i,a i

theorem total_snoc {n : ℕ} (a : Counts n) (b : ℕ) :
    total (Fin.snoc a b) = total a+b := by
  rw [total,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,total]

/-- The sum of the independent comparison counts has the actual Poisson law
with parameter equal to the number of lengths. -/
theorem product_total (n : ℕ) (f : ℕ → ℝ) (hf : ∀ x,0≤f x ∧ f x≤1) :
    productMean (fun a : Counts n ↦ f (total a)) = ∫ x, f x ∂poissonMeasure n := by
  induction n generalizing f with
  | zero =>
    rw [product_zero,integral_poissonMeasure,tsum_eq_single 0]
    · simp [total]
    · intro b hb
      simp [zero_pow hb]
  | succ n ih =>
    let g (x : ℕ) := step (fun y ↦ f (x+y))
    have hg : ∀ x, 0≤g x ∧ g x≤1 := fun x ↦ step_bounds (fun y ↦ hf _)
    rw [product_succ _ (fun a ↦ hf _)]
    simp only [total_snoc]
    change productMean (fun a : Counts n ↦ g (total a)) = _
    rw [ih _ hg,Nat.cast_succ,←poissonMeasure_conv_poissonMeasure]
    have hI : Integrable f (poissonMeasure n ∗ poissonMeasure 1) :=
      Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
        (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf z).1] using (hf z).2)
    rw [integral_conv hI]
    congr 1
    funext x
    simpa only [g,step,mass,NNReal.coe_one,one_pow,mul_one,smul_eq_mul] using
      (integral_poissonMeasure 1 (fun y ↦ f (x+y))).symm

theorem total_event (n : ℕ) (S : Set ℕ) :
    (productLaw n).real {a | total a ∈ S} = (poissonMeasure n).real S := by
  rw [←product_event]
  have h := product_total n (fun z ↦ if z∈S then (1:ℝ) else 0)
    (fun z ↦ by split_ifs <;> norm_num)
  have hm : MeasurableSet S := (Set.to_countable S).measurableSet
  exact h.trans (by simpa only [Set.indicator_apply,Pi.one_apply] using
    (integral_indicator_one (μ:=poissonMeasure n) hm))

#print axioms product_total
#print axioms total_event
end Erdos478.JointPoisson
