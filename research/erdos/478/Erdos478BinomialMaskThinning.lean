import Erdos478BinomialSmoothingOperator
import Erdos478PopulationMaskProducts

/-! Push the full population mask forward to the retained count in a
single fiber, for an arbitrary real-valued score of that count. -/
namespace Erdos478.BinomialReadout
open Finset ThinnedImages IndexRestrictions SampledRepeats
variable {α : Type*} [DecidableEq α]

theorem count_trials (V : Finset α) (s : ℝ) (P : α → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    weighted V s (fun J ↦ f (J.filter P).card)=trials s (V.filter P).card f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [weighted,subsetWeight,trials]
  | insert i V fresh ih =>
    rw [mask_insert fresh,ih]
    by_cases pi : P i
    · have step : weighted V s (fun J ↦ f ((insert i J).filter P).card)=
          weighted V s (fun J ↦ f ((J.filter P).card+1)) := by
        apply mask_congr
        intro J sub
        simp [filter_insert,pi,card_insert_of_notMem (fun h ↦ fresh (sub (mem_filter.mp h).1))]
      rw [step,ih (fun h ↦ f (h+1))]
      simp [filter_insert,pi,card_insert_of_notMem (fun h ↦ fresh (mem_filter.mp h).1),trials]
    · have step : (fun J : Finset α ↦ f ((insert i J).filter P).card)=(fun J ↦ f (J.filter P).card) := by
        funext J;simp [filter_insert,pi]
      rw [step,ih]
      simp only [filter_insert,pi,if_false]
      ring

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.count_trials
