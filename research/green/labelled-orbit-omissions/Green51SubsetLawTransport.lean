import Green51FiniteSubsetVariation

/-! # Transporting labelled subset laws through finite sample maps -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α β X X' : Type*} [Fintype α] [Fintype β] [Fintype X] [Fintype X']

theorem event_le_variation (Y : X → Finset α) (Z : X' → Finset α) (A : Finset (Finset α)) :
    |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)| ≤ variation Y Z :=
  le_sup' (fun A : Finset (Finset α) => |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)|) (mem_univ A)

theorem variation_le (Y : X → Finset α) (Z : X' → Finset α) {c : ℝ}
    (le : ∀ A : Finset (Finset α),|event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)|≤c) :
    variation Y Z ≤ c := by
  obtain ⟨A,h⟩ := variation_attained Y Z
  rw [h]
  exact le A

theorem variation_nonneg (Y : X → Finset α) (Z : X' → Finset α) : 0 ≤ variation Y Z :=
  (abs_nonneg _).trans (event_le_variation Y Z ∅)

theorem event_preimage (Y : X → Finset α) (f : Finset α → Finset β) (A : Finset (Finset β)) :
    event_mean (fun x => f (Y x)∈A)=event_mean (fun x => Y x∈univ.filter (fun S => f S∈A)) := by
  classical
  apply congrArg event_mean
  funext x
  exact propext (by simp)

theorem map_contracts (Y : X → Finset α) (Z : X' → Finset α) (f : Finset α → Finset β) :
    variation (fun x => f (Y x)) (fun x => f (Z x)) ≤ variation Y Z := by
  apply variation_le
  intro A
  simpa only [event_preimage Y f A,event_preimage Z f A] using
    event_le_variation Y Z (univ.filter (fun S => f S∈A))

theorem event_equivalence (e : X ≃ X') (P : X' → Prop) :
    event_mean (fun x => P (e x))=event_mean P := by
  unfold event_mean
  exact finite_mean_equiv e (fun x => if P x then (1:ℝ) else 0)

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.event_le_variation
#print axioms Green51LabelledOmissions.variation_le
#print axioms Green51LabelledOmissions.variation_nonneg
#print axioms Green51LabelledOmissions.event_preimage
#print axioms Green51LabelledOmissions.map_contracts
#print axioms Green51LabelledOmissions.event_equivalence
