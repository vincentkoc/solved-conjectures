import ThetaHardyTrimmedPolarity
import ThetaHardyAllHeightPrediction

/-! The arithmetic polarity predicts both canonical sign counts to lower order. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyAllHeightSigns
open ThetaHardyPredictionPolarity ThetaHardyRowPrediction ThetaHardyHeightScale
open ThetaHardyBoundaryScales ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardySignedTailCounts
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

theorem error {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) (neg : Bool) :
    Tendsto (fun i => (((aboveSign (p i) (t*√(p i:ℝ)) neg).card:ℝ)-(selected (p i) (cap (p i) t) neg).card)/
      (√(p i:ℝ)*log (p i:ℝ))) l (𝓝 0) := by
  let H i := cap (p i) t
  have tp : 0<t := by linarith
  obtain ⟨G,r,S⟩ := caps P tp 0
  simp only [Nat.add_zero] at G r S
  obtain ⟨ratio,_,tiny,_⟩ := products P r
  obtain ⟨v,z⟩ := ThetaHardyBoundaryErrors.vanishing P G r 1
  have thinCap := ThetaHardyAllHeightScales.narrow P G ratio
  have Z := ThetaHardyAllHeightPrediction.original pr P ht
  have E := z.mul S
  rw [zero_mul] at E
  have strip : Tendsto (fun i => 2*(H i:ℝ)*width (H i)/(√(p i:ℝ)*log (p i:ℝ))) l (𝓝 0) := by
    apply E.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    simp only [Nat.cast_one]
    change 2*(1:ℝ)*H i*width (H i)/scale (H i)*(scale (H i)/(root (p i)*log (p i:ℝ)))=_
    rw [div_mul_div_cancel₀ (ThetaHyperbolaDilation.scale_pos (show 0<H i from hi)).ne',mul_one]
    rfl
  have all := Z.add strip
  rw [zero_add] at all
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ all
  filter_upwards [pr,P.eventually_gt_atTop 1,G.eventually_gt_atTop 0,thinCap,(slow.1.comp G).eventually_gt_atTop 0,
    tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),v.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i pi pi1 hi pow k siz err
  let : Fact (p i).Prime := ⟨pi.1⟩
  have pp : 0<(p i:ℝ) := Nat.cast_pos.mpr pi.1.pos
  have hp : 0<(H i:ℝ) := Nat.cast_pos.mpr hi
  change (H i:ℝ)/p i<1 at siz
  rw [div_lt_iff₀ pp,one_mul] at siz
  change ThetaHardyThinPairs.allowance (1*H i) (width (H i))*H i/p i<1 at err
  rw [one_mul,div_lt_iff₀ pp,one_mul,←lt_div_iff₀ hp] at err
  let y := t*√(p i:ℝ)
  have un := selection (above (p i) y) (predicted (p i) (H i)) (positiveTest (p i) neg)
  rw [actual _ (mul_nonneg tp.le (Real.sqrt_nonneg _)) neg] at un
  have other := ThetaHardyTrimmedPolarity.discrepancy pi.2 (by exact_mod_cast siz) k pow err neg
  have tri := abs_sub_le ((aboveSign (p i) y neg).card:ℝ)
    (((predicted (p i) (H i)).filter (positiveTest (p i) neg)).card:ℝ) ((selected (p i) (H i) neg).card:ℝ)
  have d : 0≤√(p i:ℝ)*log (p i:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast pi1.le))
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg d,←add_div]
  exact div_le_div_of_nonneg_right (tri.trans (add_le_add un other)) d

#print axioms error
end Arxiv.«2501.03234».ThetaHardyAllHeightSigns
