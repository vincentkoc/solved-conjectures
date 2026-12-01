import Green51ShuffledSampleLaw

/-! # Finite averaging estimates for the size and capacity of a survivor set -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51RepairCapacity

variable {X : Type*} [Fintype X] [Nonempty X]

theorem add_mean (f g : X → ℝ) : finite_mean (fun x => f x+g x)=finite_mean f+finite_mean g := by
  simp only [finite_mean,sum_add_distrib,add_div]

theorem marked_tail (f : X → ℝ) (non : ∀ x,0≤f x) {a : ℝ} (pos : 0<a) :
    event_mean (fun x => a≤f x) ≤ finite_mean f/a := by
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm,event_mean,←finite_mean_mul]
  apply finite_mean_mono
  intro x
  split_ifs with h
  · simpa only [mul_one] using h
  · simpa using non x

theorem union_upper (P Q R : X → Prop) (sub : ∀ x,P x → Q x ∨ R x) :
    event_mean P≤event_mean Q+event_mean R := by
  unfold event_mean
  rw [←add_mean]
  apply finite_mean_mono
  intro x
  by_cases a : P x
  · rcases sub x a with b|c
    · simp only [if_pos a,if_pos b];split_ifs <;> norm_num
    · simp only [if_pos a,if_pos c];split_ifs <;> norm_num
  · simp only [if_neg a];split_ifs <;> norm_num

theorem lower_from_moments (f : X → ℝ) {μ a : ℝ} (low : a<μ) (first : finite_mean f=μ)
    (second : finite_mean (fun x => (f x)^2)≤μ*(μ+1)) :
    event_mean (fun x => f x < a) ≤ μ/(μ-a)^2 := by
  have var : finite_mean (fun x => (f x-μ)^2) ≤ μ := by
    have eq : (fun x => (f x-μ)^2)=(fun x => (f x)^2+(-2*μ)*f x+μ^2) := by funext x;ring
    rw [eq,add_mean,add_mean,finite_mean_mul,finite_mean_const,first]
    linarith
  have pos := sq_pos_of_pos (sub_pos.mpr low)
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm,event_mean,←finite_mean_mul]
  apply le_trans _ var
  apply finite_mean_mono
  intro x
  split_ifs with small
  · rw [mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr small.le) (sub_nonneg.mpr (small.trans low).le),
      mul_nonneg (sub_nonneg.mpr small.le) (sub_nonneg.mpr low.le)]
  · simpa only [mul_zero] using sq_nonneg (f x-μ)

end Green51RepairCapacity

#print axioms Green51RepairCapacity.add_mean
#print axioms Green51RepairCapacity.marked_tail
#print axioms Green51RepairCapacity.union_upper
#print axioms Green51RepairCapacity.lower_from_moments
