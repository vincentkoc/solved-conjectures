import Erdos478RepresentativeThinning
import Erdos478RetainedFactorialLayers

/-! Failure of deletion resilience equals a lower-tail event for the
actual factorial-image deficit, including all endpoint conventions. -/
open Finset
open scoped Classical
namespace Erdos478.SampledRepeats
open IndexRestrictions
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem repairable_iff (J : Finset α) (f : α → β) (r : ℕ) :
    (∃ R⊆J,(J\R).card≤r ∧ Set.InjOn f (R : Set α)) ↔ repeats J f≤r := by
  constructor
  · rintro ⟨R,sub,bound,inj⟩
    rw [card_sdiff_of_subset sub] at bound
    have sz := card_le_card (image_subset_image (f:=f) sub)
    rw [card_image_of_injOn inj] at sz
    dsimp [repeats]
    omega
  · intro bound
    obtain ⟨R,sub,inj,im⟩ := exists_subset_injOn_image_eq_of_surjOn (J : Set α) (J.image f)
      (f:=f) (by intro z hz;exact mem_image.mp hz)
    refine ⟨R,sub,?_,inj⟩
    rw [card_sdiff_of_subset sub,←card_image_of_injOn inj,im]
    exact bound

theorem factorial_failure_iff (p r : ℕ) (J : Finset ℕ) :
    deficient p (r+1) J ↔ repeats J (fun j ↦ j.factorial%p)≤r := by
  dsimp [deficient,repeats]
  omega

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.repairable_iff
#print axioms Erdos478.SampledRepeats.factorial_failure_iff
