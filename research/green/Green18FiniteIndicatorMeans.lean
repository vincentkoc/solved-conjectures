import Green18CentralizerAverages

/-! # Finite averages of indicators -/

namespace Green18FiniteIndicatorMeans

open Finset Fintype Green18CentralizerAverages

noncomputable def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem bit_bounds (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  classical
  by_cases h : P <;> simp [bit,h]

theorem sum_bit {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x, bit (P x)) = ((univ.filter P).card : ℝ) := by
  have eq (x) : bit (P x) = if P x then (1:ℝ) else 0 := by
    by_cases h : P x <;> simp [bit,h]
  simp_rw [eq]
  exact Finset.sum_boole _ _

theorem constant {X : Type*} [Fintype X] [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  simp [mean,Fintype.card_ne_zero]

theorem scale {X : Type*} [Fintype X] (a : ℝ) (f : X → ℝ) :
    mean (fun x => a * f x) = a * mean f := by simp [mean,←mul_sum,mul_div_assoc]

theorem sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by simp [mean,sum_sub_distrib,sub_div]

theorem transport {X : Type*} [Fintype X] (e : X ≃ X) (f : X → ℝ) :
    mean (fun x => f (e x)) = mean f := by rw [mean,mean,Equiv.sum_comp e f]

noncomputable def mass {X : Type*} [Fintype X] (B : Finset X) := mean (fun x => bit (x ∈ B))

theorem mass_eq {X : Type*} [Fintype X] (B : Finset X) : mass B = (B.card : ℝ)/card X := by
  classical
  have he (x : X) : bit (x∈B) = if x∈B then (1:ℝ) else 0 := by
    by_cases h : x∈B <;> simp [bit,h]
  simp_rw [mass,mean,he]
  simp

theorem bounded {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ mean f ∧ mean f ≤ 1 := by
  constructor
  · simpa only [constant] using (mean_mono (fun x => (h x).1) : mean (fun _ => 0) ≤ mean f)
  · simpa only [constant] using (mean_mono (fun x => (h x).2) : mean f ≤ mean (fun _ => 1))

theorem weighted_fibres {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (v : Y → ℝ) :
    (∑ x, v (f x)) = ∑ y, (Nat.card {x // f x=y} : ℝ) * v y := by
  classical
  calc
    _ = ∑ x, ∑ y, if f x=y then v y else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp [← Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Green18FiniteIndicatorMeans

#print axioms Green18FiniteIndicatorMeans.weighted_fibres
