import ThetaPrefixSummableDefect
import ThetaSharpPrefixMass

/-! The deficit relative to the harmonic series has a finite positive total mass. -/
noncomputable section
open Set Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaPrefixHarmonicDeficit
open ThetaPrefixSummableDefect ThetaPrefixEndpointDefect ThetaSharpPrefixMass ThetaPrefixShrinkingIntervals
open ThetaPrefixNeutralBranch ThetaPrefixInterlacing ThetaPrefixCellIntegral

def deficit (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹-mass n
def total : ℝ := ∑' n, deficit n

theorem antidiagonal (n : ℕ) : deficit (n+1) = ∑ k ∈ range (n+1), entry k (n-k) := by
  have he := transport (n+1) 0
  simp only [Nat.zero_add,Nat.add_sub_cancel] at he
  unfold deficit mass entry
  linarith only [he]

lemma nonneg (n : ℕ) : 0 ≤ deficit n := by
  cases n with
  | zero => simp [deficit,mass,tailIntegral,start,density]
  | succ n => rw [antidiagonal]; exact sum_nonneg fun k _ => (error_mass _ k).1

theorem summable : Summable deficit := by
  rw [← summable_nat_add_iff 1]
  have h := (hasSum_sum_range_mul_of_summable_norm sweight.norm sweight.norm).summable.mul_left constant
  apply Summable.of_nonneg_of_le (fun n => nonneg (n+1)) _ h
  intro n
  rw [antidiagonal,mul_sum]
  exact sum_le_sum (fun k _ => rectangle k (n-k))

private theorem first_pair {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    right (fun _ => 1) 0 x - left (fun _ => 1) 1 x ≤ errorTerm 0 x := by
  have hw := density_cone 0
  obtain ⟨ha,hb⟩ := sums hw hx
  have ht := (summable_nat_add_iff 1).mpr ha
  have hn (n : ℕ) : 0 ≤ right (density 0) n x-left (density 0) (n+1) x := sub_nonneg.mpr (between hw n hx).2.1
  have he := (hb.sub ht).le_tsum (0 : ℕ) (fun n _ => hn n)
  rw [hb.tsum_sub ht] at he
  change right (density 0) 0 x-left (density 0) 1 x ≤ left (density 0) 0 x - full (density 0) x
  rw [full,ha.tsum_sub hb]
  linarith only [he,ha.tsum_eq_zero_add]

theorem first_mass : 1/12 ≤ total := by
  have hc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have hi := ThetaPrefixShrinkingIntervals.integrable ((right_cont hc 0).sub (left_cont hc 1)) 0
  have hr := ThetaPrefixShrinkingIntervals.integrable (error_cont 0) 0
  have h := intervalIntegral.integral_mono_on (μ := volume) (start_mem 0).2 hi hr
    (fun x hx => first_pair (x := x) (by simpa [start] using hx))
  simp only [start,Nat.cast_zero,zero_add,inv_one,sub_self] at h hi hr
  simp only [Pi.sub_apply] at h
  rw [intervalIntegral.integral_sub (f := right (fun _ => 1) 0) (g := left (fun _ => 1) 1)
    (by simpa [start] using ThetaPrefixShrinkingIntervals.integrable (right_cont hc 0) 0)
    (by simpa [start] using ThetaPrefixShrinkingIntervals.integrable (left_cont hc 1) 0),
    integral_dec _ 0 le_rfl zero_le_one le_rfl,integral_inc _ 1 le_rfl zero_le_one le_rfl] at h
  have h₁ : 1/12 ≤ deficit 1 := by
    rw [show (1:ℕ) = 0+1 by rfl,antidiagonal]
    norm_num [entry,tailIntegral,start,inc,dec] at h ⊢
    exact h
  exact h₁.trans (summable.le_tsum 1 (fun n _ => nonneg n))

theorem centered :
    Tendsto (fun t : ℕ => (∑ n ∈ range t, mass n)-log t) atTop
      (𝓝 (eulerMascheroniConstant-total)) := by
  have h := tendsto_harmonic_sub_log.sub summable.hasSum.tendsto_sum_nat
  apply h.congr
  intro t
  have he : (∑ n ∈ range t, ((n : ℝ)+1)⁻¹) = (harmonic t : ℝ) := by simp [harmonic]
  simp only [deficit,Finset.sum_sub_distrib,he]
  ring

#print axioms summable
#print axioms first_mass
#print axioms centered

end Arxiv.«2501.03234».ThetaPrefixHarmonicDeficit
