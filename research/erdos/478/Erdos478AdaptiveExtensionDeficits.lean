import Erdos478FactorialDeletionRate

/-! A counterexample after adding arbitrarily chosen indices already
witnesses failure in the original sample, for the same deletion budget. -/
open Finset
open scoped Classical
namespace Erdos478.SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem extension_failure (V J : Finset α) (sub : J⊆V) (f : α → β) (r : ℕ) :
    (∃ U⊆V,J⊆U ∧ ∃ R⊆U,(U\R).card≤r ∧ Set.InjOn f (R : Set α)) ↔ repeats J f≤r := by
  constructor
  · rintro ⟨U,_,inc,repair⟩
    exact (repeats_mono f inc).trans ((repairable_iff U f r).mp repair)
  · exact fun low ↦ ⟨J,sub,Subset.rfl,(repairable_iff J f r).mpr low⟩

noncomputable def extensionFailure (p h r : ℕ) :=
  fractionIn (Ico 1 p) (fun J ↦ ∃ U⊆Ico 1 p,J⊆U ∧ ∃ R⊆U,
    (U\R).card≤r ∧ Set.InjOn (fun j : ℕ ↦ j.factorial%p) (R : Set ℕ)) h

theorem extension_fraction (p h r : ℕ) : extensionFailure p h r=IndexRestrictions.layerFailure p h (r+1) := by
  unfold extensionFailure fractionIn IndexRestrictions.layerFailure
  rw [Nat.card_Ico]
  congr 2
  apply congrArg Finset.card
  ext J
  simp only [IndexRestrictions.layer,mem_filter,mem_powersetCard]
  exact and_congr_right fun ⟨sub,_⟩ ↦ (extension_failure _ J sub _ r).trans (factorial_failure_iff p r J).symm

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.extension_failure
#print axioms Erdos478.SampledRepeats.extension_fraction
