import Green51RankCutoffCalibration
import Green51PhysicalFlatCountWindow
import Green51BoundedCountDisplacements

/-! # The Gaussian transition for fixed-codimension affine flats -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Topology

theorem gaussian_readout {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => readout n r (p n)) atTop (𝓝 (normalCDF (-x))) := by
  have cap := linear_cap hr center
  have hc : 0≤2*slope r := mul_nonneg (by norm_num) (slope_pos hr).le
  obtain ⟨small,err,_,b⟩ := linear_mark_budget p hc cap
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 1
  have transfer := transfer_decay p hc cap
  rw [Metric.tendsto_nhds]
  intro ε ep
  have pos : 0<ε/4 := by linarith
  obtain ⟨t,l,h⟩ := (((tail_decay hr).1.eventually (gt_mem_nhds pos)).and
    ((tail_decay hr).2.eventually (gt_mem_nhds pos))).exists
  have cuts := index_bounds hr t
  have low := sparse_cut_limit p (fun n => lowerIndex (n+2-r) r t) (flatTarget r) (target_pos hr) (target_grows hr) center
    (cuts.mono fun _ hn => hn.1) small err
  have high := sparse_cut_limit p (fun n => upperIndex (n+2-r) r t) (flatTarget r) (target_pos hr) (target_grows hr) center
    (cuts.mono fun _ hn => hn.2) small err
  have L := low.eventually (lt_mem_nhds (show normalCDF (-x)-ε/4< normalCDF (-x) by linarith))
  have U := high.eventually (gt_mem_nhds (show normalCDF (-x)< normalCDF (-x)+ε/4 by linarith))
  filter_upwards [index_room hr t,live,b.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024)),
    transfer.eventually (gt_mem_nhds pos),L,U] with n space m tiny e low high
  have win := Green51FixedCodimensionFlats.finite_window n t hr space.1 space.2 (p n) m tiny.le
  change lowerLoss r t<ε/4 at l
  change upperLoss r t<ε/4 at h
  change normalCDF (-x)-ε/4< below (vacancy n (p n)) n (lowerIndex (n+2-r) r t) at low
  change below (vacancy n (p n)) n (upperIndex (n+2-r) r t)< normalCDF (-x)+ε/4 at high
  change transferError n (p n)<ε/4 at e
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [win.1,win.2]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.gaussian_readout
