import ThetaHardyCountVariance
import ThetaHardyPredictionPolarity

/-! Slice the full primitive hyperbola, retaining the exceptional sign on the unit axis. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyLabelSlicing
open ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaHardyLabelAbel ThetaHardyLabelMoment

lemma shifted (f : ℕ → ℝ) (K : ℕ) :
    (∑ u∈Icc 1 K,f u)=∑ i∈range K,f (i+1) := by
  induction K with
  | zero => simp
  | succ K h => rw [sum_Icc_succ_top (by omega),sum_range_succ,h]

lemma section_row (n H b : ℕ) (hb : b∈Icc 1 H) (g : ℕ × ℕ → ℝ) :
    (∑ u∈Icc 1 H, if u%2=1 ∧ b%2=1 ∧ u.Coprime b ∧ u*b≤H
      then g (u,b)*polarity n (u,b) else 0)=
    ∑ i∈range (H/b),g (i+1,b)*sample n b (i+1) := by
  have bp := (mem_Icc.mp hb).1
  rw [←shifted (fun u => g (u,b)*sample n b u) (H/b),←sum_filter]
  let A := (Icc 1 H).filter fun u => u%2=1 ∧ b%2=1 ∧ u.Coprime b ∧ u*b≤H
  have sub : Icc 1 (H/b) ⊆ Icc 1 H := Icc_subset_Icc_right (Nat.div_le_self H b)
  have inc : A ⊆ Icc 1 (H/b) := by
    intro u hu
    obtain ⟨i,_,_,_,h⟩ := mem_filter.mp hu
    exact mem_Icc.mpr ⟨(mem_Icc.mp i).1,(Nat.le_div_iff_mul_le bp).mpr h⟩
  calc
    _ = ∑ u∈A,g (u,b)*sample n b u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨_,ou,_,_,_⟩ := mem_filter.mp hu
      simp [polarity,sample,ou]
    _ = _ := sum_subset inc (by
      intro u hu hx
      rw [off (by
        rintro ⟨a,b',c⟩
        exact hx (mem_filter.mpr ⟨sub hu,a,b',c,(Nat.le_div_iff_mul_le bp).mp (mem_Icc.mp hu).2⟩)),mul_zero])

theorem slices (n H : ℕ) (g : ℕ × ℕ → ℝ) :
    (∑ z∈labels H,g z*polarity n z)=
    ∑ b∈Icc 1 H,∑ i∈range (H/b),g (i+1,b)*sample n b (i+1) := by
  unfold labels
  rw [sum_filter,sum_product,sum_comm]
  exact sum_congr rfl (fun b hb => section_row n H b hb g)

end Arxiv.«2501.03234».ThetaHardyLabelSlicing
#print axioms Arxiv.«2501.03234».ThetaHardyLabelSlicing.slices
