import ThetaHardyPowerHeightMesh

/-! Small hyperbolas and dyadic cell selection for a maximal signed cutoff estimate. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyUniformCutoffCells
open ThetaHardyLabelMoment ThetaRowCorrelations

lemma small {H L : ℕ} (h : H≤L) (p : ℕ) : |weighted H H p|≤(L:ℝ)*(harmonic L:ℝ) := by
  unfold weighted low
  apply (abs_sum_le_sum_abs ..).trans
  have cell (d : ℕ) (m : d∈Icc 2 H) : |(1/(d:ℝ))*row d (H/d) p|≤(harmonic L:ℝ) := by
    have dp : 1≤d := le_trans (by decide : 1≤2) (mem_Icc.mp m).1
    have s := ThetaHardyMassVariance.row_abs d (H/d) p
    have z := ThetaReciprocalBlocks.harmonic_mono_real ((Nat.div_le_self H d).trans h)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/(d:ℝ))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast dp) |>.trans_eq (by norm_num))).trans (s.trans z)
  apply (sum_le_sum cell).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast (show (Icc 2 H).card≤L by rw [Nat.card_Icc];omega)
  · simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le L)

theorem choose_cell {H J k : ℕ} (j : 0<J) (hJ : J≤H) (hk : H≤J*2^k) :
    ∃ e≤k,J*2^e≤H ∧ H≤(2*J)*2^e := by
  let r := H/J
  have rp : 0<r := Nat.div_pos hJ j
  let e := Nat.log 2 r
  have bot : 2^e≤r := Nat.pow_log_le_self 2 rp.ne'
  have z : r≤2^k := (Nat.div_le_div_right hk).trans_eq (Nat.mul_div_cancel_left _ j)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) r
  have low := (Nat.le_div_iff_mul_le j).mp bot
  have top : H<(2*2^e)*J := by
    rw [←Nat.div_lt_iff_lt_mul j]
    simpa only [r,e,pow_succ,mul_comm] using hi
  refine ⟨e,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (bot.trans z),by simpa only [mul_comm] using low,?_⟩
  exact top.le.trans_eq (by ring)

end Arxiv.«2501.03234».ThetaHardyUniformCutoffCells
#print axioms Arxiv.«2501.03234».ThetaHardyUniformCutoffCells.choose_cell
