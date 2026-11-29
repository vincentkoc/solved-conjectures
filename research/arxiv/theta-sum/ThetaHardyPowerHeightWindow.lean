import ThetaHardySignedTailDisagreement
import ThetaHardyMesoscopicCounts

/-! A one-denominator rounding interval for the signed selection at general mesoscopic heights. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightWindow
open ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich ThetaHardyHeightScale ThetaHardyRowPrediction
open ThetaHardyExtremeCutoff ThetaHardyThresholdWindows ThetaHardyMesoscopicCounts ThetaExtremeHardyLabels
open ThetaPrimitiveHardyInjection

theorem shared_window {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hH : 0<H) (small : 2*H≤p.sqrt)
    (e : error p H<1) (pos : 0< innerCap p H) {y : ℝ} (lo : (p:ℝ)/(H+1:ℕ)≤y) (hi : y≤(p:ℝ)/H) :
    disagreement (above p y) (predicted p H)+2*(labels (innerCap p H)).card≤
      (above p ((p:ℝ)/(H+1:ℕ))).card+(labels H).card := by
  let L := innerCap p H
  obtain ⟨l,c,gap,_⟩ := cap_spec hH small e pos
  have le : L≤H := by
    have non : 0≤error p H := by unfold error; positivity
    have bd : (L:ℝ)≤(H:ℝ)/(1+2*error p H) := Nat.floor_le (by positivity)
    exact_mod_cast bd.trans (div_le_self (Nat.cast_nonneg _) (by linarith))
  let C := (labels L).image (rowIndex p)
  have ink : C⊆above p y := inner odd l (by linarith only [hi,gap])
  have imb : C⊆predicted p H := by
    rw [predicted_prime]
    exact image_subset_image (ThetaPrimitiveLayerMass.nested le)
  have h := shared ink imb
  have inj := injective_of_small (l.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)) c
  change disagreement (above p y) (predicted p H)+2*((labels L).image (rowIndex p)).card≤_ at h
  rw [card_image_of_injOn inj] at h
  apply h.trans
  apply Nat.add_le_add
  · apply card_le_card
    exact fun h hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,lo.trans_lt (mem_filter.mp hh).2⟩
  · rw [predicted_prime]
    exact card_image_le

theorem signed_error {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hH : 0<H) (e : error p H≤1)
    {y : ℝ} (hi : y≤(p:ℝ)/H) :
    |signedRows p (above p y)-signedRows p (predicted p H)|≤
      (disagreement (above p y) (predicted p H):ℝ)*(2*((p:ℝ)/H)) := by
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have bound : (cost p:ℝ)≤(p:ℝ)/H := by
    rw [le_div_iff₀ hp]
    simpa only [error,div_le_iff₀ pp,one_mul] using e
  have coarse : (cost p:ℝ)+(p:ℝ)/(H+1:ℕ)≤2*((p:ℝ)/H) := by
    have z : (p:ℝ)/(H+1:ℕ)≤(p:ℝ)/H := div_le_div_of_nonneg_left pp.le hp (by push_cast;linarith)
    linarith
  apply ThetaHardySignedTailDisagreement.compare
  intro h bad
  rcases bad with b|b
  · obtain ⟨a,n⟩ := mem_sdiff.mp b
    by_contra! large
    rw [predicted_prime] at n
    exact n (outer odd coarse (mem_filter.mpr ⟨(mem_filter.mp a).1,large⟩))
  · obtain ⟨a,n⟩ := mem_sdiff.mp b
    rw [predicted_prime] at a
    obtain ⟨z,_,rfl⟩ := mem_image.mp a
    have low := le_of_not_gt (fun high => n (mem_filter.mpr ⟨source_mem odd _,high⟩))
    linarith only [low,hi,div_pos pp hp]

end Arxiv.«2501.03234».ThetaHardyPowerHeightWindow
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightWindow.shared_window
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightWindow.signed_error
