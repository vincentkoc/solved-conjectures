import ThetaFixedOrderGapWindow
import ThetaFixedBandBinomialCounts
import ThetaFixedOrderCapturedConductors
import ThetaThreePrimeInteractionGap

/-! Two-sided bounds for the loss of an arbitrary fixed interaction order relative to all joint residue tables. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderInteractionGap
open ThetaDyadicTripleConductors (band)
open ThetaFixedOrderFourierLoss (extra floorRisk)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaFixedOrderResidueTables (level)
open ThetaDisjointPrimeCofactors (missing)
open ThetaConductorModelMean (coefficient)
open ThetaThreePrimeInteractionGap (sqrt_grows)

theorem lower (hAP : ProgressionMangoldt) (r : ℕ) : ∃ c : ℝ,0<c ∧ ∀ᶠ H : ℕ in atTop,
    c<((H.sqrt:ℝ)*log H.sqrt)^(r+1)*(floorRisk r H-missing (level H)) := by
  obtain ⟨c,pos,finite⟩ := ThetaFixedOrderGapWindow.finite hAP
  let k := r+1
  let a := c/((2:ℝ)^k)^2
  have ap : 0<a := by dsimp [a];positivity
  have bp : 0<a*(1/(k.factorial:ℝ)) := by positivity
  refine ⟨a*(1/(k.factorial:ℝ))/2,by positivity,?_⟩
  have cnt := (ThetaFixedBandBinomialCounts.original hAP k).const_mul a
  filter_upwards [sqrt_grows.eventually (cnt.eventually_const_lt (half_lt_self bp)),
    sqrt_grows.eventually (eventually_ge_atTop 2)] with H lower large
  let x := H.sqrt
  have bounds : 2*x≤H := (Nat.mul_le_mul_right x large).trans (Nat.sqrt_le H)
  have L := finite (r:=r) (H:=H) (x:=x) le_rfl bounds large
  have xp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have lp : 0<log (x:ℝ) := log_pos (Nat.one_lt_cast.mpr large)
  let t : ℝ := (band 1 x).card.choose k
  change _<a*(t*(log x/x)^k) at lower
  change t*c/((2*(x:ℝ))^k)^2≤extra r H at L
  change _<((x:ℝ)*log x)^k*(missing (level H)+extra r H-missing (level H))
  rw [add_sub_cancel_left]
  apply lower.trans_le
  calc a*(t*(log x/x)^k)=((x:ℝ)*log x)^k*(t*c/((2*x)^k)^2) := by
         dsimp only [a]
         rw [div_pow,mul_pow,mul_pow]
         field_simp [xp.ne']
       _≤_ := mul_le_mul_of_nonneg_left L (pow_nonneg (mul_nonneg xp.le lp.le) k)

theorem upper (hAP : ProgressionMangoldt) {r : ℕ} (rp : 0<r) {C : ℝ} (hc : coefficient<C) :
    ∀ᶠ H : ℕ in atTop,(H.sqrt:ℝ)^(r+1)*(floorRisk r H-missing (level H))<C := by
  have grow : Tendsto (ThetaFixedOrderCapturedConductors.cutoff r) atTop atTop :=
    sqrt_grows.atTop_pow (Nat.succ_pos r)
  have tail := (ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance hAP).1).comp grow
  filter_upwards [tail.eventually_lt_const hc,eventually_gt_atTop 0] with H u h
  have bound := (ThetaFixedOrderCapturedConductors.bounded rp h hAP).2
  simpa only [floorRisk,add_sub_cancel_left,ThetaFixedOrderCapturedConductors.cutoff,Nat.cast_pow] using
    (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (ThetaFixedOrderCapturedConductors.cutoff r H))).trans_lt u

end Arxiv.«2501.03234».ThetaFixedOrderInteractionGap
#print axioms Arxiv.«2501.03234».ThetaFixedOrderInteractionGap.lower
#print axioms Arxiv.«2501.03234».ThetaFixedOrderInteractionGap.upper
