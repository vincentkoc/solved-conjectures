import ThetaHardyPowerHeightInverse
import ThetaHardySignedTailQuarter

/-! Signed rounding transfer at every growing cutoff smaller than the square root. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightSignedTransfer
open ThetaHardySignedTailApproximation ThetaHardyFullCharge ThetaHardyThresholdSandwich
open ThetaHardyRowPrediction ThetaHardyThresholdWindows
open ThetaOddHyperbolaCount (scale)

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {y : ι → ℝ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (G : Tendsto H l atTop)
    (tiny : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    (threshold : ∀ᶠ i in l,(p i:ℝ)/(H i+1:ℕ)≤y i ∧ y i≤(p i:ℝ)/H i) :
    Tendsto (fun i => (signedRows (p i) (above (p i) (y i))-(p i:ℝ)*massCharge (p i) (H i))/
      ((p i:ℝ)*(1+log (H i:ℝ)))) l (𝓝 0) := by
  have pred := (ThetaHardyPowerHeightInverse.original pr G tiny threshold).mul_const 2
  have lg := (tendsto_const_nhds (x:=(1:ℝ))).add_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G))
  have u := pred.add ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop lg)
  rw [zero_mul,add_zero] at u
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ u
  filter_upwards [pr,G.eventually_gt_atTop 0,threshold,
    tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (small_error (pr.mono (fun _ h => h.1)) tiny).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i pi hi th sz err
  let : Fact (p i).Prime := ⟨pi.1⟩
  let A := above (p i) (y i)
  let B := predicted (p i) (H i)
  have pp : (0:ℝ)<p i := Nat.cast_pos.mpr pi.1.pos
  have hp : (0:ℝ)<H i := Nat.cast_pos.mpr hi
  have lp : 0<1+log (H i:ℝ) := by linarith only [log_nonneg (show (1:ℝ)≤H i by exact_mod_cast hi)]
  have bd := (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos) : (0:ℝ)<(p i).sqrt)).mp sz
  have two : (2:ℝ)*H i≤(p i).sqrt := by linarith
  have ns : 2*H i≤(p i).sqrt := by exact_mod_cast two
  have rad := Nat.sqrt_le (p i)
  have sq := Nat.mul_self_le_mul_self ns
  have cap : 2*(H i)^2<p i := by nlinarith only [rad,sq,Nat.mul_pos hi hi]
  have sm : H i<p i := (show H i≤(p i).sqrt by omega).trans_lt (Nat.sqrt_lt_self pi.1.one_lt)
  have sqr : (H i:ℝ)^2≤p i := by exact_mod_cast (show (H i)^2≤p i by omega)
  have close := ThetaHardyPowerHeightWindow.signed_error pi.2 hi err.le th.2
  have approx := ThetaHardySignedTailApproximation.original pi.2 sm cap
  have tri := abs_add_le (signedRows (p i) A-signedRows (p i) B) (signedRows (p i) B-(p i:ℝ)*massCharge (p i) (H i))
  rw [sub_add_sub_cancel] at tri
  have z := tri.trans (add_le_add close (approx.trans (mul_le_mul_of_nonneg_left sqr (by norm_num : (0:ℝ)≤6))))
  change |(signedRows (p i) A-(p i:ℝ)*massCharge (p i) (H i))/((p i:ℝ)*(1+log (H i:ℝ)))|≤
    (disagreement A B:ℝ)/scale (H i)*2+6/(1+log (H i:ℝ))
  rw [abs_div,abs_of_pos (mul_pos pp lp)]
  apply (div_le_div_of_nonneg_right z (mul_pos pp lp).le).trans_eq
  unfold scale
  field_simp [pp.ne',hp.ne',lp.ne']
  <;> ring

end Arxiv.«2501.03234».ThetaHardyPowerHeightSignedTransfer
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightSignedTransfer.original
