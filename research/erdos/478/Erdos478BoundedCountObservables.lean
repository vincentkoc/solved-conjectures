import Erdos478PoissonAtomErrorBudget
import Erdos478ConditionalFixedHits

/-! Truncate a bounded statistic of an integer observable using one binomial moment. -/

namespace Erdos478.JointPoisson
open Finset FrobeniusCounts
variable {I : Type*} [Fintype I]

noncomputable def atom (Z : I → ℕ) (b : ℕ) : ℝ :=
  uniform I (fun i ↦ if Z i = b then 1 else 0)

private theorem low_sum (Z : I → ℕ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ b∈range n, atom Z b*f b =
      uniform I (fun i ↦ if Z i<n then f (Z i) else 0) := by
  let u (b : ℕ) : I → ℝ := fun i ↦ if Z i=b then 1 else 0
  have term (b) : atom Z b*f b = uniform I (f b • u b) := by
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [sum_congr rfl (fun b _ ↦ term b), ← map_sum]
  congr 1
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,u, mul_ite, mul_one, mul_zero]
  simp

theorem finite_test_cut (Z : I → ℕ) (f : ℕ → ℝ) (hf : ∀ b, 0≤f b ∧ f b≤1) (n : ℕ)
    (moment : uniform I (fun i ↦ ((Z i).choose n : ℝ)) = 1/(n.factorial:ℝ)) :
    0≤uniform I (fun i ↦ f (Z i))-∑ b∈range n,atom Z b*f b ∧
    uniform I (fun i ↦ f (Z i))-∑ b∈range n,atom Z b*f b ≤ 1/(n.factorial:ℝ) := by
  rw [low_sum]
  let lo (i : I) : ℝ := if Z i<n then f (Z i) else 0
  let diff (i : I) := f (Z i)-lo i
  change 0≤uniform I _-uniform I lo ∧ uniform I _-uniform I lo ≤ _
  rw [←map_sub]
  change 0≤uniform I diff ∧ uniform I diff ≤ _
  constructor
  · apply uniform_nonneg
    intro i
    dsimp [diff,lo]
    split_ifs <;> simp [hf]
  · rw [←moment]
    apply uniform_mono
    intro i
    dsimp [diff,lo]
    split_ifs with h
    · simp
    · rw [sub_zero]
      exact (hf _).2.trans (by exact_mod_cast Nat.choose_pos (by omega : n≤Z i))

#print axioms finite_test_cut
end Erdos478.JointPoisson
