import Green51MarkedPoissonLayerLimits

/-! # Truncation in cardinality for arbitrary labelled events -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α X : Type*} [Fintype X]

noncomputable def sizeLayer (A : Finset (Finset α)) (b : ℕ) : Finset (Finset α) :=
  A.filter (fun S => S.card=b)

theorem layer_size (A : Finset (Finset α)) (b : ℕ) : ∀ S∈sizeLayer A b,S.card=b :=
  fun _ h => (mem_filter.mp h).2

noncomputable def shortMass (A : Finset (Finset α)) (B : ℕ) (Y : X → Finset α) : ℝ :=
  ∑ b∈range B,event_mean (fun x => Y x∈sizeLayer A b)

theorem short_identity (A : Finset (Finset α)) (B : ℕ) (Y : X → Finset α) :
    shortMass A B Y = finite_mean (fun x => if Y x∈A ∧ (Y x).card<B then 1 else 0) := by
  classical
  have point (x : X) : (∑ b∈range B,if Y x∈sizeLayer A b then (1:ℝ) else 0)=
      if Y x∈A ∧ (Y x).card<B then 1 else 0 := by
    by_cases mem : Y x∈A <;> simp [sizeLayer,mem,eq_comm]
  simp_rw [←point]
  rw [finite_mean_sum]
  unfold shortMass
  apply sum_congr rfl
  intro b _
  unfold event_mean
  apply congrArg finite_mean
  funext x
  by_cases h : Y x∈sizeLayer A b <;> simp [h]

theorem mean_subtract (f g : X → ℝ) :
    finite_mean f-finite_mean g=finite_mean (fun x => f x-g x) := by
  simp only [finite_mean,←sub_div,sum_sub_distrib]

theorem short_error (A : Finset (Finset α)) (B : ℕ) (Y : X → Finset α) (pos : 0<B) :
    |event_mean (fun x => Y x∈A)-shortMass A B Y| ≤ orderMoment Y 1/(B:ℝ) := by
  classical
  rw [short_identity,event_mean,mean_subtract]
  have hp : (0:ℝ)<(B:ℝ) := by exact_mod_cast pos
  apply (abs_le.mpr ⟨?_,?_⟩)
  · have non : 0≤orderMoment Y 1/(B:ℝ) := by
      unfold orderMoment finite_mean
      positivity
    apply (neg_nonpos.mpr non).trans
    unfold finite_mean
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro x _
    by_cases m : Y x∈A <;> by_cases c : (Y x).card<B <;> simp [m,c]
  · rw [le_div_iff₀ hp,mul_comm,←finite_mean_mul]
    unfold orderMoment
    apply finite_mean_mono
    intro x
    by_cases m : Y x∈A <;> by_cases c : (Y x).card<B <;>
      simp [m,c] <;> exact_mod_cast (Nat.le_of_not_gt c)

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.sizeLayer
#print axioms Green51LabelledOmissions.layer_size
#print axioms Green51LabelledOmissions.shortMass
#print axioms Green51LabelledOmissions.short_identity
#print axioms Green51LabelledOmissions.mean_subtract
#print axioms Green51LabelledOmissions.short_error
