import Green51BinomialSliceMode
import Green35SidonSamplingMoments

/-! # Bounding fixed-size risks by finite independent-sampling risks -/

open scoped Pointwise

open Finset Green35SidonRounding
open scoped Classical
namespace Green51PartitionFailure

noncomputable def slice_rate {α : Type*} [DecidableEq α] (A : Finset α) (m : ℕ)
    (R : Finset α → Prop) : ℝ :=
  ((A.powersetCard m).filter R).card / (A.card.choose m:ℝ)

theorem from_independent {α : Type*} [DecidableEq α] (A : Finset α)
    {m : ℕ} (hm : 0 < m) (hk : m < A.card) (R : Finset α → Prop) :
    slice_rate A m R ≤ (A.card+1:ℝ)*expect A (fun _ => (m:ℝ)/A.card)
      (fun B => if R B then 1 else 0) := by
  classical
  let p : ℝ := m/A.card
  let F := (A.powersetCard m).filter R
  let W := p^m*(1-p)^(A.card-m)
  have denom : 0 < (A.card.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have posA : (0:ℝ) < A.card := by exact_mod_cast (hm.trans hk)
  have pp : p∈Set.Icc 0 1 := ⟨div_nonneg (by positivity) posA.le,(div_le_one posA).mpr (by exact_mod_cast hk.le)⟩
  have sumF : (F.card:ℝ)*W ≤ expect A (fun _ => p) (fun B => if R B then 1 else 0) := by
    have sub : F ⊆ A.powerset := fun B h => mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h).1).1
    calc (F.card:ℝ)*W = ∑ B∈F,weight A (fun _ => p) B*(if R B then 1 else 0) := by
           rw [show (F.card:ℝ)*W=∑ _B∈F,W by simp]
           apply sum_congr rfl
           intro B hb
           obtain ⟨level,yes⟩ := mem_filter.mp hb
           obtain ⟨inc,size⟩ := mem_powersetCard.mp level
           simp [weight,W,yes,size,card_sdiff_of_subset inc]
         _ ≤ ∑ B∈A.powerset,weight A (fun _ => p) B*(if R B then 1 else 0) :=
           sum_le_sum_of_subset_of_nonneg sub (fun B h _ => mul_nonneg
             (weight_nonneg (mem_powerset.mp h) (fun _ _ => pp)) (by split <;> norm_num))
  have mode := mean_slice_mass hm hk
  change 1 ≤ (A.card+1:ℝ)*bin_term A.card m p at mode
  change (F.card:ℝ)/(A.card.choose m:ℝ) ≤ _
  calc _ = (F.card:ℝ)/(A.card.choose m:ℝ)*1 := (mul_one _).symm
       _ ≤ (F.card:ℝ)/(A.card.choose m:ℝ)*((A.card+1:ℝ)*bin_term A.card m p) :=
             mul_le_mul_of_nonneg_left mode (by positivity)
       _ = (A.card+1:ℝ)*((F.card:ℝ)*W) := by unfold bin_term W;field_simp <;> ring
       _ ≤ _ := mul_le_mul_of_nonneg_left sumF (by positivity)

end Green51PartitionFailure

#print axioms Green51PartitionFailure.slice_rate
#print axioms Green51PartitionFailure.from_independent
