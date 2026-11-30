import ThetaHardyUniformMovingCharge
import ThetaHardyUniformMiddleScale
import ThetaHardyPowerHeightSignedTransfer

/-! Signed height selection when both the height above the square root and the reciprocal cutoff grow. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformMiddleLaw
open ThetaHardyPrimeExceptionFilter ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich ThetaHardyFullCharge
open ThetaHardyPowerHeightIndex (index)

def residual (p : ℕ) (y : ℝ) := (signedRows p (above p y)/(p:ℝ)-log ((p:ℝ)/y)/2)/log (p:ℝ)

theorem original {l : Filter ℕ} (lpr : l≤primes) {y : ℕ → ℝ}
    (V : Tendsto (fun p : ℕ => (p:ℝ)/y p) l atTop) (Y : Tendsto (fun p : ℕ => y p/√(p:ℝ)) l atTop) :
    Tendsto (fun p : ℕ => residual p (y p)) l (𝓝 0) := by
  let H p := index p (y p)
  have P := top.mono_left lpr
  obtain ⟨G,r,cap,th,logdiff⟩ := ThetaHardyUniformMiddleScale.bounds P V Y
  have err := ThetaHardyPowerHeightSignedTransfer.original (p:=id) (H:=H) (odd.filter_mono lpr) G r th
  have c := ThetaHardyUniformMovingCharge.original lpr G (by norm_num : (0:ℝ)<1) cap
  let f (p : ℕ) := (1+log (H p:ℝ))/log (p:ℝ)
  have bd : IsBoundedUnder (· ≤ ·) l ((‖·‖) ∘ f) := by
    apply isBoundedUnder_of_eventually_le (a:=(2:ℝ))
    filter_upwards [cap,G.eventually_gt_atTop 0,P.eventually_gt_atTop 1,
      (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)).eventually_gt_atTop 1] with p lim h pr lg
    change 1<log (p:ℝ) at lg
    have hp : (0:ℝ)<H p := Nat.cast_pos.mpr h
    have pp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p from pr.le)
    have cmp : (H p:ℝ)≤p := (by simpa only [one_mul] using lim : (H p:ℝ)≤√(p:ℝ)).trans (sqrt_le_self_iff.mpr (Or.inr pp))
    have lp := log_nonneg (show (1:ℝ)≤H p by exact_mod_cast h)
    change ‖(1+log (H p:ℝ))/log (p:ℝ)‖≤2
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by linarith) (by linarith)),div_le_iff₀ (by linarith)]
    linarith only [log_le_log hp cmp,lg]
  have sum := ((err.zero_mul_isBoundedUnder_le bd).add c).add (logdiff.div_const 2)
  simp only [zero_add,zero_div] at sum
  apply sum.congr'
  filter_upwards [G.eventually_gt_atTop 0,P.eventually_gt_atTop 1] with p h pr
  change 1<p at pr
  have pp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have lp := (log_pos (show (1:ℝ)<p by exact_mod_cast pr)).ne'
  have lh : 0<1+log (H p:ℝ) := by linarith only [log_nonneg (show (1:ℝ)≤H p by exact_mod_cast h)]
  change (signedRows p (above p (y p))-(p:ℝ)*massCharge p (H p))/((p:ℝ)*(1+log (H p:ℝ)))*f p+
    (massCharge p (H p)-log (H p:ℝ)/2)/log (p:ℝ)+(log (H p:ℝ)-log ((p:ℝ)/y p))/log (p:ℝ)/2=_
  unfold f residual
  field_simp [pp,lp,lh.ne']
  ring

end Arxiv.«2501.03234».ThetaHardyUniformMiddleLaw
#print axioms Arxiv.«2501.03234».ThetaHardyUniformMiddleLaw.original
