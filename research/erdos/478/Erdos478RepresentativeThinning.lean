import Erdos478ThinnedSubsetObservables
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Avoiding all but one representative of each occupied fiber leaves
an injective sample. This supplies a generating-function bound for the
actual number of repeat indices even when a fiber is very large. -/
open Finset
namespace Erdos478.SampledRepeats
open IndexRestrictions
open scoped Classical
variable {α β : Type*}

noncomputable def freeIndicator (f : α → β) (A : Finset α) : ℝ := if Set.InjOn f (A : Set α) then 1 else 0

theorem indicator_nonnegative (f : α → β) (A : Finset α) : 0≤freeIndicator f A := by
  unfold freeIndicator
  split <;> norm_num

theorem contained_weight {R J : Finset α} (sub : R⊆J) (y : ℝ) :
    ∑ A∈R.powerset,subsetWeight J A y (1-y)=(1-y)^(J.card-R.card) := by
  have term (A : Finset α) (ha : A∈R.powerset) :
      subsetWeight J A y (1-y)=(1-y)^(J.card-R.card)*subsetWeight R A y (1-y) := by
    have ar := card_le_card (mem_powerset.mp ha)
    have rj := card_le_card sub
    rw [subsetWeight,subsetWeight,show J.card-A.card=(J.card-R.card)+(R.card-A.card) by omega,pow_add]
    ring
  rw [sum_congr rfl term,←mul_sum]
  simp only [subsetWeight,sum_pow_mul_eq_add_pow,add_sub_cancel,one_pow,mul_one]

variable [DecidableEq β]

def repeats (J : Finset α) (f : α → β) := J.card-(J.image f).card

theorem representative_bound (J : Finset α) (f : α → β) {y : ℝ} (hy : 0≤y) (y1 : y≤1) :
    (1-y)^(repeats J f)≤weighted J y (freeIndicator f) := by
  obtain ⟨R,sub,inj,im⟩ := exists_subset_injOn_image_eq_of_surjOn (J : Set α) (J.image f)
    (f:=f) (by intro z hz;exact mem_image.mp hz)
  have sz : R.card=(J.image f).card := by rw [←im,card_image_of_injOn inj]
  rw [repeats,←sz,←contained_weight sub y]
  calc
    _ = ∑ A∈R.powerset,subsetWeight J A y (1-y)*freeIndicator f A := by
      apply sum_congr rfl
      intro A ha
      simp [freeIndicator,inj.mono (mem_powerset.mp ha)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr sub)
      (fun A _ _ ↦ mul_nonneg (weights_nonnegative _ _ hy y1) (indicator_nonnegative _ _))

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.contained_weight
#print axioms Erdos478.SampledRepeats.representative_bound
