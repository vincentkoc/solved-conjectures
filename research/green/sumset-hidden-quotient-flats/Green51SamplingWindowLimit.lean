import Green51ActualQuotientSampling
import Green51MovingSamplingRanks
import Green51GaussianFlatReadout
import Green51ConditionalRelativeFlats

/-! # The limiting chance of indistinguishable samples from an unknown flat -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Filter Finset Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Topology Classical

theorem close_limit {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) {x t δ : ℝ}
    (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 t)) :
    Tendsto (fun n => closeMass n r (h n) (p n) δ) atTop (𝓝 (normalCDF (-(slope r*t)-x))) := by
  let b := fun n => n-h n+2-r
  have cap := linear_cap hr center
  have hc := mul_nonneg (by norm_num : (0:ℝ)≤2) (slope_pos hr).le
  obtain ⟨small,err,_,budget0⟩ := linear_mark_budget p hc cap
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 1
  have transfer := transfer_decay p hc cap
  obtain ⟨hroom,remain⟩ := remaining_grows hr h samples
  rw [Metric.tendsto_nhds]
  intro ε ep
  have epos : 0<ε/4 := by linarith
  have ll : Tendsto (fun s => lowerLoss r s/(δ/2)^2) atTop (𝓝 0) := by simpa using (tail_decay hr).1.div_const ((δ/2)^2)
  have uu : Tendsto (fun s => upperLoss r s/(1-δ)) atTop (𝓝 0) := by simpa using (tail_decay hr).2.div_const (1-δ)
  obtain ⟨s,la,ua⟩ := ((ll.eventually (gt_mem_nhds epos)).and (uu.eventually (gt_mem_nhds epos))).exists
  have bounds := remain.eventually (index_bounds hr s)
  have room := remain.eventually (index_room hr s)
  have lc := moving_cut hr h samples (fun n => lowerIndex (b n) r s) (bounds.mono fun n hn => hn.1)
  have uc := moving_cut hr h samples (fun n => upperIndex (b n) r s) (bounds.mono fun n hn => hn.2)
  have l := below_moving p _ (flatTarget r) (target_pos hr) (target_grows hr) center lc small err
  have u := below_moving p _ (flatTarget r) (target_pos hr) (target_grows hr) center uc small err
  let a := normalCDF (-(slope r*t)-x)
  have low := l.eventually (lt_mem_nhds (show a-ε/4< a by linarith))
  have high := u.eventually (gt_mem_nhds (show a< a+ε/4 by linarith))
  filter_upwards [hroom,room,live,budget0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024)),
    transfer.eventually (gt_mem_nhds epos),low,high] with n hn rr m tiny tr lhs rhs
  have aroom : r< n-h n+2 := rr.1
  have full : n+2=b n+h n+r := by dsimp [b];omega
  have win := finite_query_window n (b n) (h n) s hr (by omega) full rr.2 (p n) dp dl m tiny.le
  change lowerLoss r s/(δ/2)^2<ε/4 at la
  change upperLoss r s/(1-δ)<ε/4 at ua
  change a-ε/4< below (vacancy n (p n)) n (lowerIndex (b n) r s) at lhs
  change below (vacancy n (p n)) n (upperIndex (b n) r s)< a+ε/4 at rhs
  change transferError n (p n)<ε/4 at tr
  change dist (closeMass n r (h n) (p n) δ) a<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [win.1,win.2]

noncomputable def farMass (n r h : ℕ) (p δ : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  0< contained r A ∧ δ< distance r h A)

theorem far_partition (n r h : ℕ) (p δ : ℝ) : farMass n r h p δ+closeMass n r h p δ=present n r p := by
  unfold farMass closeMass present prob
  rw [←expect_add]
  apply expect_congr_on
  intro A _
  by_cases hz : 0< contained r A <;> by_cases hd : δ< distance r h A <;> simp [hz,hd,le_of_not_gt,not_le_of_gt]

theorem conditional_limit {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) {x t δ : ℝ}
    (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget r n)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n r (h n) (p n) δ/present n r (p n)) atTop (𝓝 (1-normalCDF (-(slope r*t)-x)/normalCDF (-x))) := by
  have occ : Tendsto (fun n => present n r (p n)) atTop (𝓝 (normalCDF (-x))) := by
    apply (gaussian_readout hr p center).congr'
    filter_upwards [eventually_ge_atTop r] with n hn
    exact (present_eq (by omega : r< n+2) (p n)).symm
  have q := (occ.sub (close_limit hr p h dp dl center samples)).div occ (Green51AffineCountConcentration.cdf_positive (-x)).ne'
  rw [sub_div,div_self (Green51AffineCountConcentration.cdf_positive (-x)).ne'] at q
  exact q.congr' (Eventually.of_forall fun n => by
    have e := far_partition n r (h n) (p n) δ
    change (present n r (p n)-closeMass n r (h n) (p n) δ)/present n r (p n)=_
    rw [show present n r (p n)-closeMass n r (h n) (p n) δ=farMass n r (h n) (p n) δ by linarith])

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.close_limit
#print axioms Green51HiddenQuotientExperiments.far_partition
#print axioms Green51HiddenQuotientExperiments.conditional_limit
