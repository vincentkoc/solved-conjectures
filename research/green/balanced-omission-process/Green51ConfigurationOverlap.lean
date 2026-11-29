import Green51FiniteOmissionAtoms
import Green51IndependentOmissionMarks

/-! # Comparison of event probabilities using common configuration mass -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions

theorem finite_overlap_deficit {ι : Type*} (T : Finset ι) (f g : ι → ℝ)
    (hf : ∑ x∈T,f x=1) (hg : ∑ x∈T,g x=1) :
    (∑ x∈T,|f x-g x|)/2=1-∑ x∈T,min (f x) (g x) := by
  have eq' (x) : |f x-g x|=f x+g x-2*min (f x) (g x) := by
    rcases le_total (f x) (g x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  simp_rw [eq']
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,hf,hg]
  ring

theorem finite_event_discrepancy {ι : Type*} (T E : Finset ι) (hE : E⊆T) (f g : ι → ℝ)
    (hf : ∑ x∈T,f x=1) (hg : ∑ x∈T,g x=1) :
    |(∑ x∈E,f x)-(∑ x∈E,g x)| ≤ (∑ x∈T,|f x-g x|)/2 := by
  classical
  let d := fun x => f x-g x
  have zero : ∑ x∈T,d x=0 := by simp [d,sum_sub_distrib,hf,hg]
  have balance : (∑ x∈T\E,d x) = -(∑ x∈E,d x) := by
    linarith only [Finset.sum_sdiff hE (f:=d),zero]
  have h := Finset.abs_sum_le_sum_abs d E
  have hc := Finset.abs_sum_le_sum_abs d (T\E)
  rw [balance,abs_neg] at hc
  have total := Finset.sum_sdiff hE (f:=fun x => |d x|)
  rw [←sum_sub_distrib]
  change |∑ x∈E,d x| ≤ (∑ x∈T,|d x|)/2
  linarith

theorem level_overlap_le {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : Finset ι → ℝ)
    (pos : ∀ S∈U.powerset,0 ≤ f S) (k : ℕ) :
    (∑ b∈range k,∑ S∈U.powersetCard b,f S) ≤ ∑ S∈U.powerset,f S := by
  classical
  have levels (b : ℕ) : U.powersetCard b=U.powerset.filter (fun S => S.card=b) := by
    ext S
    simp [mem_powersetCard]
  simp_rw [levels]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun S hS _ => pos S hS)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.finite_overlap_deficit
#print axioms Green51BalancedOmissions.finite_event_discrepancy
#print axioms Green51BalancedOmissions.level_overlap_le
