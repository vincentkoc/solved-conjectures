import Green51FrobeniusShearCharacters

/-! # Uniform cancellation of negative normalized Frobenius shear phases -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs
open scoped Classical Topology

namespace Green51ReducedTrace

theorem negative_budget {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (r : ℕ) (c : ℕ → K) (neg : shearMean r c < 0) :
    |shearMean r c|^(2^r) ≤ (((4*2^r)*2^r : ℕ):ℝ)/(Fintype.card K:ℝ) := by
  classical
  induction r with
  | zero =>
    have value : shearMean 0 c = 1 := by simp [shearMean,tower,additive,sign_zero,Fintype.card_ne_zero]
    linarith
  | succ r ih =>
    by_cases top : c r = 0
    · rw [mean_drop c top] at neg ⊢
      have pows : (2:ℕ)^r ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
      have scale : 4*2^r*2^r ≤ 4*2^(r+1)*2^(r+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 pows) pows
      exact (pow_le_pow_of_le_one (abs_nonneg _) (mean_le_one r c) pows).trans <|
        (ih neg).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr scale) (by positivity))
    · by_cases zero : r = 0
      · rw [zero] at neg
        exact False.elim ((not_lt_of_ge (linear_nonnegative c)) neg)
      · have pows : (2:ℕ)^r ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
        have small : weight (bits r)-1 ≤ 4*2^(r+1) := by rw [weight_bits]; omega
        exact (highest_bound (Nat.pos_of_ne_zero zero) c top).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ small)) (by positivity))

theorem negative_eventually (r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ c : ℕ → K n, -ε < shearMean r c := by
  have limit := (tendsto_const_div_atTop_nhds_zero_nat ((((4*2^r)*2^r : ℕ):ℝ))).comp grow
  filter_upwards [limit.eventually_lt_const (pow_pos pos (2^r))] with n small
  intro c
  by_contra! bad
  have neg : shearMean r c < 0 := by linarith
  have comparison : ε ≤ |shearMean r c| := by rw [abs_of_neg neg]; linarith
  have h := (pow_le_pow_left₀ pos.le comparison (2^r)).trans (negative_budget r c neg)
  exact (not_lt_of_ge h) small

end Green51ReducedTrace

#print axioms Green51ReducedTrace.negative_budget
#print axioms Green51ReducedTrace.negative_eventually
