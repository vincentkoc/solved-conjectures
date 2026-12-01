import Erdos478FiberLogSurvival

open Finset
open scoped BigOperators

namespace Erdos478.FiberLogSurvival

variable {ι : Type*}

/-- Each index represents one occupied fiber, of cardinality `b i + 1`. -/
def pairMass (I : Finset ι) (b : ι → ℕ) : ℕ := ∑ i ∈ I, b i * (b i + 1)

noncomputable def bernoulliFree (I : Finset ι) (b : ι → ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ I, (1-x) ^ b i * (1 + (b i : ℝ) * x)

theorem log_product (I : Finset ι) (b : ι → ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Real.exp (∑ i ∈ I, logFactor (b i) x) = bernoulliFree I b x := by
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro i _
  have ha : 0 < 1 - x := by linarith
  have hb : 0 < 1 + (b i : ℝ) * x := by positivity
  rw [logFactor, Real.exp_add, Real.exp_log hb, mul_comm (b i : ℝ),
    ← Real.rpow_def_of_pos ha, Real.rpow_natCast]

theorem mass_cast (I : Finset ι) (b : ι → ℕ) :
    (pairMass I b : ℝ) = ∑ i ∈ I, (b i : ℝ) * (b i + 1) := by
  simp [pairMass]

theorem bernoulli_lower (I : Finset ι) (b : ι → ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Real.exp ((pairMass I b : ℝ) * (Real.log (1-x) + x)) ≤ bernoulliFree I b x := by
  rw [← log_product I b hx h1, Real.exp_le_exp, mass_cast, sum_mul]
  exact sum_le_sum fun i _ => factor_lower (b i) x (Nat.cast_nonneg _) hx h1

theorem bernoulli_upper (I : Finset ι) (b : ι → ℕ) {A x : ℝ} (hA : 0 < A)
    (cap : ∀ i ∈ I, (b i : ℝ) ≤ A) (hx : 0 ≤ x) (h1 : x < 1) :
    bernoulliFree I b x ≤ Real.exp ((pairMass I b : ℝ) / A^2 * (Real.log (1+A*x) - A*x)) := by
  rw [← log_product I b hx h1, Real.exp_le_exp, mass_cast, sum_div, sum_mul]
  exact sum_le_sum fun i hi => factor_upper (b i) A x (Nat.cast_nonneg _) hA (cap i hi) hx h1

theorem fiber_le_sqrt_mass (I : Finset ι) (b : ι → ℕ) {i : ι} (hi : i ∈ I) :
    (b i : ℝ) ≤ Real.sqrt (pairMass I b) := by
  have hh : b i * (b i + 1) ≤ pairMass I b :=
    single_le_sum (fun j _ => Nat.zero_le (b j*(b j+1))) hi
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show b i ^ 2 ≤ pairMass I b by nlinarith)

theorem intrinsic_upper (I : Finset ι) (b : ι → ℕ) {x : ℝ} (hv : 0 < pairMass I b)
    (hx : 0 ≤ x) (h1 : x < 1) :
    bernoulliFree I b x ≤ (1+Real.sqrt (pairMass I b)*x) * Real.exp (-(Real.sqrt (pairMass I b)*x)) := by
  have pos : (0 : ℝ) < pairMass I b := by exact_mod_cast hv
  have hs := Real.sqrt_pos.2 pos
  have hh := bernoulli_upper I b hs (fun _ hi => fiber_le_sqrt_mass I b hi) hx h1
  rwa [Real.sq_sqrt pos.le, div_self pos.ne', one_mul, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (by positivity)] at hh

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.bernoulli_lower
#print axioms Erdos478.FiberLogSurvival.bernoulli_upper
#print axioms Erdos478.FiberLogSurvival.intrinsic_upper
