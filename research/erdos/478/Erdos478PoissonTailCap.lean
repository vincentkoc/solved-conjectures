import Mathlib.Probability.Distributions.Poisson.Basic

/-! Bounded observables and an explicit factorial tail for Poisson(1). -/

namespace Erdos478.JointPoisson
open ProbabilityTheory Real Finset

/-- Unit-rate Poisson point mass, in real coordinates. -/
noncomputable def mass (n : ℕ) : ℝ := Real.exp (-1)/n.factorial

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity

theorem mass_hasSum : HasSum mass 1 := by
  change HasSum (fun n : ℕ ↦ Real.exp (-1)/(n.factorial:ℝ)) 1
  simpa using hasSum_one_poissonMeasure 1

theorem tail_point (i n : ℕ) : mass (i+n) ≤ (1/(n.factorial:ℝ))*mass i := by
  have bd : i.factorial*n.factorial ≤ (i+n).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i n)
  have b : (i.factorial:ℝ)*n.factorial ≤ (i+n).factorial := by exact_mod_cast bd
  unfold mass
  calc
    _ ≤ Real.exp (-1) / ((i.factorial:ℝ)*n.factorial) := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) b
    _ = _ := by ring

theorem mass_tail (n : ℕ) : ∑' i, mass (i+n) ≤ 1/(n.factorial:ℝ) := by
  have h := (mass_hasSum.summable.comp_injective (add_left_injective n))
  have g := mass_hasSum.summable.mul_left (1/(n.factorial:ℝ))
  calc
    _ ≤ ∑' i, (1/(n.factorial:ℝ))*mass i := Summable.tsum_le_tsum (fun i ↦ tail_point i n) h g
    _ = _ := by rw [tsum_mul_left, mass_hasSum.tsum_eq, mul_one]

/-- Expectation of a bounded statistic against independent Poisson input
at a single coordinate. -/
noncomputable def step (f : ℕ → ℝ) := ∑' b, mass b*f b

theorem summable_weight {f : ℕ → ℝ} (hf : ∀ b, 0≤f b ∧ f b≤1) :
    Summable (fun b ↦ mass b*f b) := by
  apply Summable.of_nonneg_of_le (fun b ↦ mul_nonneg (mass_nonneg _) (hf b).1) _ mass_hasSum.summable
  intro b
  exact mul_le_of_le_one_right (mass_nonneg _) (hf b).2

theorem step_bounds {f : ℕ → ℝ} (hf : ∀ b, 0≤f b ∧ f b≤1) : 0≤step f ∧ step f≤1 := by
  refine ⟨tsum_nonneg (fun b ↦ mul_nonneg (mass_nonneg _) (hf b).1), ?_⟩
  rw [step, ← mass_hasSum.tsum_eq]
  exact Summable.tsum_le_tsum (fun b ↦ mul_le_of_le_one_right (mass_nonneg _) (hf b).2)
    (summable_weight hf) mass_hasSum.summable

theorem step_truncate {f : ℕ → ℝ} (hf : ∀ b, 0≤f b ∧ f b≤1) (n : ℕ) :
    0 ≤ step f-∑ b ∈ range n,mass b*f b ∧ step f-∑ b ∈ range n,mass b*f b ≤ 1/(n.factorial:ℝ) := by
  have hs := summable_weight hf
  have tail := hs.sum_add_tsum_nat_add n
  have htail : step f - ∑ b ∈ range n,mass b*f b = ∑' i, mass (i+n)*f (i+n) := by
    unfold step
    linarith
  rw [htail]
  refine ⟨tsum_nonneg (fun i ↦ mul_nonneg (mass_nonneg _) (hf _).1),?_⟩
  apply le_trans _ (mass_tail n)
  exact Summable.tsum_le_tsum (fun i ↦ mul_le_of_le_one_right (mass_nonneg _) (hf _).2)
    (hs.comp_injective (add_left_injective n)) (mass_hasSum.summable.comp_injective (add_left_injective n))

#print axioms mass_tail
#print axioms step_truncate
end Erdos478.JointPoisson
