import ThetaHardySparseEnergy

/-! The moving reciprocal hyperbola approximates the full off-diagonal in ordinary prime mean square. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseOffDiagonal
open ThetaHardySparseEnergy ThetaHardySparseLowRows ThetaPrimeTailTransfer ThetaRowCorrelations
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardyUniformPrimeMoment (lowerRows)
open ThetaHardyUniformCutoffMoment (tail)
open ThetaHardyLabelMoment (weighted)
open ThetaNaturalPrimeMeans (primeMean)

theorem original : Tendsto (energy (fun p => scale*scaledOff p-weighted (height p) (height p) p)) atTop (𝓝 0) := by
  obtain ⟨C,c,tails⟩ := ThetaHardySparsePrimeTail.original
  have growth : Tendsto denominatorWeight atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun T : ℕ => 1/denominatorWeight T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp growth).const_mul (1:ℝ)
  have decay := (inv.pow 2).const_mul C
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at decay
  have sc : 0< scale := by unfold scale;positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/16
  have pos : 0<δ := by dsimp [δ];positivity
  obtain ⟨T,ht,good,m⟩ := ((eventually_gt_atTop 0).and ((decay.eventually_le_const pos).and
    (prime_model_approximation_eventually (show 0<δ/scale^2 by positivity)))).exists
  obtain ⟨V,near,cone⟩ := ((uniform T (sqrt_pos.mpr pos)).and m).exists
  let a (p : ℕ) := scale*(scaledOff p-model T V p)
  let b (p : ℕ) := scale*model T V p-lowerRows T (height p) p
  let h (p : ℕ) := tail T (height p) p
  have smallB : ∀ᶠ X : ℕ in atTop,energy b X≤2*δ := by
    apply small pos
    filter_upwards [ThetaHardyDoubleLogCutoff.grows.eventually near] with p z _
    have v := z p
    change |b p|≤√δ at v
    nlinarith only [sq_le_sq' (abs_le.mp v).1 (abs_le.mp v).2,Real.sq_sqrt pos.le]
  have counts := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [cone,smallB,tails T ht,counts.eventually_gt_atTop 0] with X con low high primePos
  have co : primeMean (fun p => (scaledOff p-model T V p)^2) X≤δ/scale^2 := (div_le_iff₀ primePos).mpr con
  have aeq : energy a X=scale^2*primeMean (fun p => (scaledOff p-model T V p)^2) X := by
    unfold energy a
    simp only [mul_pow]
    exact mul_mean _ _ _
  have A : energy a X≤δ := by
    rw [aeq]
    apply (mul_le_mul_of_nonneg_left co (sq_nonneg _)).trans_eq
    field_simp
  have H : energy h X≤δ := high.trans good
  have E : (fun p => scale*scaledOff p-weighted (height p) (height p) p)=(fun p => a p+b p-h p) := by
    funext p
    rw [ThetaHardyUniformPrimeMoment.split T]
    dsimp [a,b,h]
    ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg _ _),E]
  have all := three a b h X
  dsimp only [δ] at A low H
  linarith

end Arxiv.«2501.03234».ThetaHardySparseOffDiagonal
#print axioms Arxiv.«2501.03234».ThetaHardySparseOffDiagonal.original
