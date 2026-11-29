import ThetaHardyPredictionPolarity

/-! The arithmetic polarity predicts both canonical sign counts to lower order. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBoundarySigns
open ThetaHardyPredictionPolarity ThetaHardyRowPrediction ThetaHardyHeightScale
open ThetaHardyBoundaryScales ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardySignedTailCounts
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

theorem error {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 4<t) (neg : Bool) :
    Tendsto (fun i => (((aboveSign (p i) (t*√(p i:ℝ)) neg).card:ℝ)-(selected (p i) (cap (p i) t) neg).card)/
      (√(p i:ℝ)*log (p i:ℝ))) l (𝓝 0) := by
  let H i := cap (p i) t
  have tp : 0<t := by linarith
  obtain ⟨G,r,_⟩ := caps P tp 0
  simp only [Nat.add_zero] at G r
  have h : 4*(1/t)<1 := by rw [mul_one_div,div_lt_one tp];exact ht
  have m : 1/t<1/2 := (div_lt_div_iff₀ tp (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  have Z := ThetaHardyBoundaryPrediction.original pr P ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ Z
  filter_upwards [pr,P.eventually_gt_atTop 1,G.eventually_gt_atTop 0,r.eventually (gt_mem_nhds m),
    (products P r).2.2.2.eventually (gt_mem_nhds h)] with i pi pi1 hi rat rough
  let : Fact (p i).Prime := ⟨pi.1⟩
  have spp : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
  change (H i:ℝ)/(p i).sqrt<1/2 at rat
  rw [div_lt_iff₀ spp] at rat
  have sm : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [rat])
  have pow : 2*(H i)^2<p i := by
    have g := Nat.mul_self_le_mul_self sm
    have z := Nat.sqrt_le (p i)
    nlinarith only [g,z,Nat.mul_pos hi hi]
  have pp : (0:ℝ)<p i := Nat.cast_pos.mpr pi.1.pos
  have hp : (0:ℝ)<H i := Nat.cast_pos.mpr hi
  have co : (cost (p i):ℝ)<(p i:ℝ)/H i := by
    rw [lt_div_iff₀ hp]
    exact (lt_of_lt_of_eq ((div_lt_iff₀ pp).mp rough) (one_mul _))
  let y := t*√(p i:ℝ)
  have un := selection (above (p i) y) (predicted (p i) (H i)) (positiveTest (p i) neg)
  rw [actual _ (mul_nonneg tp.le (Real.sqrt_nonneg _)) neg,predicted_filter pi.2 (by omega) pow co] at un
  have d : 0≤√(p i:ℝ)*log (p i:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast pi1.le))
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg d]
  exact div_le_div_of_nonneg_right un d

#print axioms error
end Arxiv.«2501.03234».ThetaHardyBoundarySigns
