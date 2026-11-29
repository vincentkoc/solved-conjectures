import ThetaHardyPowerHeightRemainder
import ThetaHardyPowerHeightSchedules
import ThetaHardyPowerHeightSignedTransfer

/-! Signed sum above reciprocal thresholds for any schedule between two proportional power cutoffs. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightCharge
open ThetaHardyFullCharge ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich
open ThetaHardyPrimeExceptionFilter

theorem original {a b β : ℝ} (ha : 0<a) (hb : 0<b) (pos : 0<β) (half : β<1/2)
    {H : ℕ → ℕ} {y : ℕ → ℝ} (lo : ∀ᶠ p : ℕ in primes,a*(p:ℝ)^β≤H p)
    (hi : ∀ᶠ p : ℕ in primes,(H p:ℝ)≤b*(p:ℝ)^β)
    (threshold : ∀ᶠ p : ℕ in primes,(p:ℝ)/(H p+1:ℕ)≤y p ∧ y p≤(p:ℝ)/H p) :
    Tendsto (fun p : ℕ => signedRows p (above p (y p))/((p:ℝ)*log p)) primes (𝓝 (β/2)) := by
  obtain ⟨G,small,L⟩ := ThetaHardyPowerHeightSchedules.scales (p:=id) top ha hb pos half lo hi
  have axis := ThetaHardyPowerHeightSchedules.axis top G L
  have cost := ThetaHardyPowerHeightRemainder.original ha hb pos half lo hi
  have add := axis.add cost
  rw [add_zero] at add
  have Q : Tendsto (fun p : ℕ => massCharge p (H p)/log (p:ℝ)) primes (𝓝 (β/2)) :=
    add.congr fun p => by rw [mass_eq,add_div];rfl
  have err := ThetaHardyPowerHeightSignedTransfer.original (p:=id) odd G small threshold
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp top))
  have E := (err.mul (z.add L)).add Q
  rw [zero_mul,zero_add] at E
  apply E.congr'
  filter_upwards [odd,G.eventually_gt_atTop 0] with p pr hp
  have pp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr pr.1.ne_zero
  have lp := (log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)).ne'
  have lh : 0<1+log (H p:ℝ) := by linarith only [log_nonneg (show (1:ℝ)≤H p by exact_mod_cast hp)]
  change (signedRows p (above p (y p))-(p:ℝ)*massCharge p (H p))/((p:ℝ)*(1+log (H p:ℝ)))*
    (1/log (p:ℝ)+log (H p:ℝ)/log (p:ℝ))+massCharge p (H p)/log (p:ℝ)=_
  field_simp [pp,lp,lh.ne']
  ring

end Arxiv.«2501.03234».ThetaHardyPowerHeightCharge
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightCharge.original
