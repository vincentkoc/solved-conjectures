import Green18FiniteIndicatorMeans

/-! # Dispersed evaluations transfer lower bounds for averages -/

namespace Green18DispersedEvaluations

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans

variable {X D Y : Type*} [Fintype X] [Fintype D] [Nonempty D] [Fintype Y]

theorem aggregate (eval : X → D → Y) (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y ∧ v y ≤ 1)
    (bad : Finset D) (K : ℕ) {τ : ℝ}
    (low : ∀ x, τ ≤ mean (fun d => v (eval x d)))
    (good : ∀ d ∉ bad, ∀ y, Nat.card {x // eval x d=y} ≤ K) :
    (card X:ℝ) * (τ - (bad.card : ℝ)/card D) ≤ K * ∑ y, v y := by
  classical
  let S (d : D) := ∑ x, v (eval x d)
  have B : 0 ≤ (K:ℝ) * ∑ y, v y :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun y _ => (hv y).1))
  have upper (d : D) : S d ≤ K * (∑ y, v y) + bit (d∈bad) * card X := by
    by_cases h : d∈bad
    · have hh : S d ≤ ∑ _x : X, (1:ℝ) := sum_le_sum (fun x _ => (hv _).2)
      simp [bit,h] at hh ⊢
      linarith
    · simp only [bit,if_neg h,zero_mul,add_zero,S,weighted_fibres,mul_sum]
      exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast good d h y) (hv y).1)
  have lowerSum : (card X:ℝ) * (τ * card D) ≤ ∑ d, S d := by
    rw [← Finset.sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset X)) (fun x _ => (le_div_iff₀ (by positivity)).mp (low x)))
  have upperSum := sum_le_sum (s := univ) (fun d _ => upper d)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_bit,
    Finset.filter_mem_eq_inter,univ_inter] at upperSum
  have bound := lowerSum.trans upperSum
  apply (le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ)<card D))
  field_simp at *
  linarith

end Green18DispersedEvaluations

#print axioms Green18DispersedEvaluations.aggregate
