import Green51FiniteIncidenceMoments
import Mathlib.Data.Nat.Choose.Cast

/-! # Mean square error of the fraction of covering colours -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions

theorem mean_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    finite_mean (fun x => f x+g x)=finite_mean f+finite_mean g := by
  simp only [finite_mean,sum_add_distrib,add_div]

theorem mean_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    finite_mean (fun x => f x-g x)=finite_mean f-finite_mean g := by
  simp only [finite_mean,sum_sub_distrib,sub_div]

theorem coverage_variance_identity {X : Type*} [Fintype X] [Nonempty X]
    (g : X → ℕ) (l a : ℝ) :
    finite_mean (fun x => ((g x:ℝ)/l-a)^2)=
      2*(finite_mean (fun x => ((g x).choose 2:ℝ))/l^2)+
      (finite_mean (fun x => (g x:ℝ))/l)/l-2*a*(finite_mean (fun x => (g x:ℝ))/l)+a^2 := by
  have moment (x : X) : ((g x:ℝ)/l-a)^2=
       (2/l^2)*((g x).choose 2:ℝ)+(1/l^2)*(g x:ℝ)-(2*a/l)*(g x:ℝ)+a^2 := by
    rw [Nat.cast_choose_two ℝ]
    ring
  simp_rw [moment]
  rw [mean_add,mean_sub,mean_add,finite_mean_mul,finite_mean_mul,finite_mean_mul,finite_mean_const]
  ring

theorem coverage_deviation_bound {X : Type*} [Fintype X] (f : X → ℝ) (a : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ε^2*event_mean (fun x => ε ≤ |f x-a|) ≤ finite_mean (fun x => (f x-a)^2) := by
  unfold event_mean
  rw [←finite_mean_mul]
  apply finite_mean_mono
  intro x
  by_cases h : ε ≤ |f x-a|
  · simp only [h,if_pos,mul_one]
    simpa only [sq_abs] using pow_le_pow_left₀ ep.le h 2
  · simp [h,sq_nonneg]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.mean_add
#print axioms Green51BalancedOmissions.mean_sub
#print axioms Green51BalancedOmissions.coverage_variance_identity
#print axioms Green51BalancedOmissions.coverage_deviation_bound
