import Erdos478PoissonTailCap
import Mathlib.Data.Nat.Choose.Sum

/-! Summing the atom-wise alternating-group errors over the entire range. -/

namespace Erdos478.JointPoisson
open Finset

/-- Uniform single-coordinate error for tests taking values in [0,1]. -/
noncomputable def cost (n : ℕ) : ℝ := ((2:ℝ)^n+1)/n.factorial

theorem atom_budget {n b : ℕ} (hb : b≤n) :
    1/((b.factorial:ℝ)*(2*((n-b)/2)+1).factorial) ≤ (n.choose b:ℝ)/n.factorial := by
  have hst : (n-b).factorial ≤ (2*((n-b)/2)+1).factorial := Nat.factorial_le (by omega)
  have hq : (n.choose b:ℝ)*b.factorial*(n-b).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  calc
    _ ≤ 1/((b.factorial:ℝ)*(n-b).factorial) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    _ = _ := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      linarith

theorem binomial_budget (n : ℕ) :
    ∑ b ∈ range n, (n.choose b:ℝ)/n.factorial ≤ (2:ℝ)^n/n.factorial := by
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : ∑ b ∈ range n, n.choose b ≤ 2^n := by
    rw [←Nat.sum_range_choose n,sum_range_succ]
    omega
  exact_mod_cast h

theorem test_error {n : ℕ} (f : ℕ → ℝ) (hf : ∀ b, 0≤f b ∧ f b≤1)
    (p : ℕ → ℝ) (v : ℝ)
    (atoms : ∀ b<n, |p b-mass b| ≤ (n.choose b:ℝ)/n.factorial)
    (cut : 0≤v-∑ b∈range n,p b*f b ∧ v-∑ b∈range n,p b*f b ≤ 1/(n.factorial:ℝ)) :
    |v-step f| ≤ cost n := by
  have hc : |(∑ b∈range n,p b*f b)-(∑ b∈range n,mass b*f b)| ≤ (2:ℝ)^n/n.factorial := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ b∈range n, |p b*f b-mass b*f b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b∈range n, (n.choose b:ℝ)/n.factorial := by
        apply sum_le_sum
        intro b hb
        rw [←sub_mul,abs_mul,abs_of_nonneg (hf b).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf b).2).trans (atoms b (mem_range.mp hb))
      _ ≤ _ := binomial_budget n
  have ht := step_truncate hf n
  have hab := abs_le.mp hc
  unfold cost
  rw [add_div]
  exact abs_le.mpr ⟨by linarith [cut.1, ht.2, hab.1], by linarith [cut.2,ht.1,hab.2]⟩

#print axioms atom_budget
#print axioms binomial_budget
#print axioms test_error
end Erdos478.JointPoisson
