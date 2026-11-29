import ThetaPrefixCellIntegral

/-! Mass discarded by a finite alphabet after an arbitrary number of ECF steps. -/
noncomputable section
open Set Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixAlphabetLoss
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch ThetaPrefixCellIntegral ThetaPrefixCutoffJacobian

def cutoff (K : ℕ) : ℝ := (2*(K : ℝ)+1)⁻¹

lemma cutoff_mem (K : ℕ) : cutoff K ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 1 ≤ 2*(K : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr h⟩

lemma inner {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable (hf.mono ?_)
  exact fun x hx => ⟨(le_min ha.1 hb.1).trans hx.1,hx.2.trans (max_le ha.2 hb.2)⟩

theorem remove_first {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (K : ℕ) :
    (∫ x in (0 : ℝ)..1, transfer K f x) = ∫ x in cutoff K..1, f x := by
  let pair (i : ℕ) (x : ℝ) := left f i x + right f i x
  have hi (i : ℕ) : ContinuousOn (pair i) (Icc (0 : ℝ) 1) := (left_cont hf i).add (right_cont hf i)
  unfold transfer
  rw [intervalIntegral.integral_finsetSum (fun i _ => inner (hi i) (by norm_num) (by norm_num))]
  induction K with
  | zero => simp [cutoff]
  | succ k ih =>
    rw [sum_range_succ, ih]
    rw [intervalIntegral.integral_add (inner (left_cont hf k) (by norm_num) (by norm_num))
      (inner (right_cont hf k) (by norm_num) (by norm_num))]
    rw [integral_inc f k le_rfl zero_le_one le_rfl,integral_dec f k le_rfl zero_le_one le_rfl]
    have mid : inc k 0 = dec k 0 := by simp [inc,dec]
    have top : inc k 1 = cutoff k := by unfold inc cutoff; congr 1; ring
    have bot : dec k 1 = cutoff (k+1) := by unfold dec cutoff; push_cast; congr 1
    rw [mid,top,bot]
    have hm := dec_mem k (x := 0) (by norm_num)
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (inner hf (cutoff_mem (k+1)) hm)
      (inner hf hm (cutoff_mem k))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (inner hf (cutoff_mem (k+1)) (cutoff_mem k))
      (inner hf (cutoff_mem k) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num))
    linarith

theorem loss (K t : ℕ) (hK : 0 < K) :
    1 - (∫ x in (0 : ℝ)..1, jacobian K t x) ≤ (t : ℝ)*(4/3)*cutoff K := by
  have hm := cutoff_mem K
  have hcut : cutoff K ≤ 1/2 := by
    have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
    unfold cutoff
    rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  induction t with
  | zero => simp [jacobian]
  | succ t ih =>
    have cs := ThetaPrefixCutoffJacobian.continuous K t
    have hp := remove_first cs K
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (inner cs (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hm)
      (inner cs hm (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num))
    have h₂ := hole_mass K t (δ := cutoff K) ⟨hm.1,hcut⟩
    simp only [jacobian,Nat.cast_add,Nat.cast_one]
    rw [hp]
    linarith

#print axioms remove_first
#print axioms loss

end Arxiv.«2501.03234».ThetaPrefixAlphabetLoss
