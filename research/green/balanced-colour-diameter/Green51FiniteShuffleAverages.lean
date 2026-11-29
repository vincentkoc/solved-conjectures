import Green51PermutationEventFractions

/-! # Finite averaging over permutations that preserve earlier observations -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions

noncomputable def finite_mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

theorem finite_mean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (le : ∀ x,f x ≤ g x) :
    finite_mean f ≤ finite_mean g := by
  unfold finite_mean
  gcongr with x
  exact le x

theorem finite_mean_const {X : Type*} [Fintype X] [Nonempty X] (a : ℝ) :
    finite_mean (fun _ : X => a)=a := by
  classical
  have pos : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [finite_mean,nsmul_eq_mul,mul_div_cancel_left₀, pos]

theorem finite_mean_mul {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) :
    finite_mean (fun x => c*f x)=c*finite_mean f := by
  simp only [finite_mean,←mul_sum,mul_div_assoc]

theorem finite_mean_swap {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    finite_mean (fun x => finite_mean (f x))=finite_mean (fun y => finite_mean (fun x => f x y)) := by
  unfold finite_mean
  simp only [←sum_div]
  rw [sum_comm,div_right_comm]

theorem finite_mean_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    finite_mean (fun x => f (e x))=finite_mean f := by
  classical
  rw [finite_mean,finite_mean,Fintype.card_congr e,e.sum_comp]

theorem finite_mean_shuffles {G H : Type*} [Group G] [Fintype G] [Fintype H] [Nonempty H]
    (e : H → G) (f : G → ℝ) :
    finite_mean (fun g => finite_mean (fun h => f (g*e h)))=finite_mean f := by
  rw [finite_mean_swap]
  have same (h : H) : finite_mean (fun g => f (g*e h))=finite_mean f :=
    finite_mean_equiv (Equiv.mulRight (e h)) f
  simp only [same,finite_mean_const]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.finite_mean
#print axioms Green51BalancedOmissions.finite_mean_mono
#print axioms Green51BalancedOmissions.finite_mean_const
#print axioms Green51BalancedOmissions.finite_mean_mul
#print axioms Green51BalancedOmissions.finite_mean_swap
#print axioms Green51BalancedOmissions.finite_mean_equiv
#print axioms Green51BalancedOmissions.finite_mean_shuffles
