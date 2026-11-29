import ThetaHardySignedTailMass

/-! A lower bound for weighted primitive signs gives a bound for their share in the original tail. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyWeightedShareTransfer
open ThetaHardySignedTailMass ThetaHardyAbsoluteTailMass ThetaHardyLargeRowMass
open ThetaHardyThresholdWindows ThetaHardyThresholdSandwich ThetaHardyTotalLabelWeight ThetaHardyExtremeCutoff
open ThetaHardySignedLabelWeight ThetaPrimitiveLayerMass ThetaHyperbolaLogMass ThetaHyperbolaDilation

theorem lower {ι : Type*} {l : Filter ι} {p H L : ι → ℕ}
    (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (hH : Tendsto H l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    (lr : Tendsto (fun i => (L i:ℝ)/H i) l (𝓝 1)) (c : ℝ) (neg : Bool)
    (inner : ∀ᶠ i in l,L i≤H i ∧ L i≤(p i).sqrt ∧ 2*(L i)^2<p i ∧
      (p i:ℝ)/H i+cost (p i)<(p i:ℝ)/L i ∧
      c*W (L i)-12*(2+level (L i))≤4*mass (indicator (p i) neg) (L i))
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ i in l,c/4-ε< share (p i) (H i) neg := by
  obtain ⟨w,e,_⟩ := models (hp.mono fun _ x => x.1) hH h lr
  have S := log_top.comp hH
  have G : Tendsto (fun i => logScale (H i)^2) l atTop := by
    simpa only [pow_two,logScale,Function.comp_apply] using S.atTop_mul_atTop₀ S
  have Z : Tendsto (fun i => 12*(2+logScale (H i))/logScale (H i)^2) l (𝓝 0) := by
    have j := ((tendsto_const_nhds (x:=(24:ℝ))).div_atTop G).add ((tendsto_const_nhds (x:=(12:ℝ))).div_atTop S)
    rw [add_zero] at j
    apply j.congr'
    filter_upwards [hH.eventually_gt_atTop 0] with i hi
    change 24/logScale (H i)^2+12/logScale (H i)=_
    field_simp [(log_pos hi).ne']
    ring
  have T := ThetaHardyAbsoluteTailMass.original hp hH h
  have F := ((((w.const_mul c).sub Z).sub (e.const_mul 4)).div T (by positivity)).div_const 4
  rw [mul_zero,sub_zero,sub_zero,mul_div_cancel_right₀ _ (by positivity : (1:ℝ)/π^2≠0)] at F
  have bound := F.eventually (lt_mem_nhds (show c/4-ε<c/4 by linarith))
  have nz := T.eventually (lt_mem_nhds (by positivity : (0:ℝ)<1/π^2))
  have lg := (dilation (by norm_num : (0:ℝ)<1) hH lr).1
  filter_upwards [bound,nz,inner,hp,hH.eventually_gt_atTop 0,lg.eventually_gt_atTop 0] with i b non ins prim hi li
  let : Fact (p i).Prime := ⟨prim.1⟩
  let J := logScale (H i)^2
  let N := subtotal (p i) ((p i:ℝ)/H i)
  have jp : 0<J := pow_pos (log_pos hi) _
  have np : 0<N := (div_pos_iff_of_pos_right jp).mp non
  have t := compare prim.2 ins.2.1 ins.2.2.1 neg ins.2.2.2.1
  have m := ins.2.2.2.2
  have harm : level (L i)≤logScale (H i) := by
    exact (harmonic_le_one_add_log _).trans (add_le_add_right (log_le_log (Nat.cast_pos.mpr li) (by exact_mod_cast ins.1)) 1)
  change c/4-ε<(c*(W (L i)/J)-12*(2+logScale (H i))/J-4*(allowance (p i) (L i)/J))/(N/J)/4 at b
  rw [←mul_div_assoc,←mul_div_assoc,←sub_div,←sub_div,div_div_div_cancel_right₀ jp.ne',
    lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ np] at b
  unfold share
  change c/4-ε < _/N
  rw [lt_div_iff₀ np]
  linarith only [m,t,b,harm]

#print axioms lower
end Arxiv.«2501.03234».ThetaHardyWeightedShareTransfer
