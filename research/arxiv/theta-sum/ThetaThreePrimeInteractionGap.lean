import ThetaThreePrimeGapWindow
import ThetaPairwiseRiskComparison

/-! The first error term left by pairwise residue access has power exponent three halves, up to three logarithms. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaThreePrimeInteractionGap
open ThetaDyadicTripleConductors (band)
open ThetaPairwiseFourierLoss (extra floorRisk)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaPairwiseResidueTables (level)
open ThetaDisjointPrimeCofactors (missing)
open ThetaConductorModelMean (coefficient)

lemma sqrt_grows : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b)] with H hh
  simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hh

theorem lower (hAP : ProgressionMangoldt) : ∃ c : ℝ,0<c ∧ ∀ᶠ H : ℕ in atTop,
    c<((H.sqrt:ℝ)*log H.sqrt)^3*(floorRisk H-missing (level H)) := by
  obtain ⟨c,pos,finite⟩ := ThetaThreePrimeGapWindow.finite hAP
  refine ⟨c/4096,by positivity,?_⟩
  have counts := ((ThetaThreePrimeGapWindow.count_limit hAP (k:=1) (by decide)).mul
    (ThetaThreePrimeGapWindow.count_limit hAP (k:=2) (by decide))).mul
    (ThetaThreePrimeGapWindow.count_limit hAP (k:=4) (by decide))
  have hi : (1:ℝ)<(↑(1:ℕ):ℝ)*↑(2:ℕ)*↑(4:ℕ) := by norm_num
  filter_upwards [sqrt_grows.eventually (counts.eventually_const_lt hi),sqrt_grows.eventually (eventually_ge_atTop 8)] with H total large
  let x := H.sqrt
  have scale : 8*x≤H := (Nat.mul_le_mul_right x large).trans (Nat.sqrt_le H)
  have L := finite (H:=H) (x:=x) le_rfl scale (by omega)
  have xp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have logp : 0<log x := log_pos (Nat.one_lt_cast.mpr (by omega))
  have P : 0<(64*(x:ℝ)^3)^2 := by positivity
  have F := (div_le_iff₀ P).mp L
  change 1<((band 1 x).card*log x/x)*((band 2 x).card*log x/x)*((band 4 x).card*log x/x) at total
  have T : (x:ℝ)^3<((band 1 x).card:ℝ)*(band 2 x).card*(band 4 x).card*(log x)^3 := by
    field_simp [xp.ne'] at total
    nlinarith only [total]
  have B := (mul_lt_mul_of_pos_right T pos).trans_le (show
      ((band 1 x).card:ℝ)*(band 2 x).card*(band 4 x).card*log x^3*c≤extra H*(64*x^3)^2*log x^3 by
    nlinarith only [mul_le_mul_of_nonneg_right F (pow_nonneg logp.le 3)])
  change c/4096<((x:ℝ)*log x)^3*(missing (level H)+extra H-missing (level H))
  rw [add_sub_cancel_left]
  apply (mul_lt_mul_iff_right₀ (pow_pos xp 3)).mp
  nlinarith only [B]

theorem upper (hAP : ProgressionMangoldt) {C : ℝ} (hc : coefficient<C) :
    ∀ᶠ H : ℕ in atTop,((H*H.sqrt:ℕ):ℝ)*(floorRisk H-missing (level H))<C := by
  have grow : Tendsto (fun n : ℕ => n*n.sqrt) atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop 1] with n lo;exact Nat.le_mul_of_pos_right n (Nat.sqrt_pos.mpr lo)) tendsto_id
  have tail := (ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance hAP).1).comp grow
  filter_upwards [tail.eventually_lt_const hc,eventually_gt_atTop 0] with H u h
  have bound := (ThetaPairwiseCapturedConductors.bounded h hAP).2
  simpa only [floorRisk,add_sub_cancel_left] using (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (H*H.sqrt))).trans_lt u

end Arxiv.«2501.03234».ThetaThreePrimeInteractionGap
#print axioms Arxiv.«2501.03234».ThetaThreePrimeInteractionGap.lower
#print axioms Arxiv.«2501.03234».ThetaThreePrimeInteractionGap.upper
