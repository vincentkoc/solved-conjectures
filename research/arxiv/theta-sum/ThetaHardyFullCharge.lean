import ThetaHardyLabelSlicing
import ThetaHardyMassVariance

/-! The two signed hyperbola statistics differ from their periodic models only on the unit axis. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyFullCharge
open ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaHardyLabelSlicing
open ThetaRowCorrelations

def countCharge (n H : ℕ) := ∑ z∈labels H,polarity n z
def massCharge (n H : ℕ) := ∑ z∈labels H,((z.1:ℝ)*z.2)⁻¹*polarity n z
def axis (H : ℕ) (g : ℕ → ℝ) := ∑ i∈range H,if (i+1)%2=1 then g (i+1) else 0

lemma split (n H : ℕ) (g : ℕ × ℕ → ℝ) :
    (∑ z∈labels H,g z*polarity n z)=axis H (fun u => g (u,1))+
      ∑ d∈Icc 2 H,∑ i∈range (H/d),g (i+1,d)*(wave n d (i+1):ℝ) := by
  rw [ThetaHardyLabelSlicing.slices]
  by_cases h : H=0
  · subst H;simp [axis]
  · have ins : Icc 1 H=insert 1 (Icc 2 H) := by ext u;simp only [mem_Icc,mem_insert];omega
    rw [ins,sum_insert (by simp),Nat.div_one]
    congr 1
    · unfold axis
      apply sum_congr rfl
      intro i _
      simp [sample]
    · apply sum_congr rfl
      intro d hd
      have hn : d≠1 := by have := (mem_Icc.mp hd).1;omega
      simp only [sample,if_neg hn]

theorem count_eq (n H : ℕ) : countCharge n H=axis H (fun _ => 1)+unweighted H H n := by
  simpa [countCharge,unweighted] using split n H (fun _ => 1)

theorem mass_eq (n H : ℕ) : massCharge n H=axis H (fun u => (u:ℝ)⁻¹)+weighted H H n := by
  rw [massCharge,split]
  simp only [Nat.cast_one,mul_one,weighted,low,row,mul_sum]
  congr 1
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro u _
  push_cast
  rw [mul_inv_rev,one_div,mul_assoc]

lemma axis_count (H : ℕ) : |axis H (fun _ => 1)|≤H := by
  unfold axis
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s:=range H) (fun i _ =>
    (show |if (i+1)%2=1 then (1:ℝ) else 0|≤1 by split_ifs <;> norm_num))

lemma axis_mass (H : ℕ) : |axis H (fun u => (u:ℝ)⁻¹)|≤(harmonic H:ℝ) := by
  unfold axis harmonic
  push_cast
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  split_ifs
  · exact (abs_of_nonneg (by positivity)).le
  · rw [abs_zero];positivity

end Arxiv.«2501.03234».ThetaHardyFullCharge
#print axioms Arxiv.«2501.03234».ThetaHardyFullCharge.count_eq
#print axioms Arxiv.«2501.03234».ThetaHardyFullCharge.mass_eq
