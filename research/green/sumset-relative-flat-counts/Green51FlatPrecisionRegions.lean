import Green51MarkedRelativeFlats
import Green51PhysicalFlatCountWindow
import Green51GaussianFlatReadout

/-! # A transfer principle for events with distinct lower and upper cardinality regimes -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Green51ConditionalPlaneRanks
open scoped Classical Topology

theorem dimension_comparison (d t : ℕ) {r : ℕ} (hr : 0< r) (room : r≤ d)
    (space : t≤⌊slope r*((d-r:ℕ):ℝ)⌋₊) {q ε : ℝ} (lo : 0≤ q) (hi : q≤1) (ep : 0<ε)
    (P : ℕ → Finset (Cube d) → Prop)
    (early : ∀ k,k< lowerIndex (d-r) r t → ∀ D,P k D → inaccurate (d-r) r k ε D)
    (late : ∀ k,upperIndex (d-r) r t≤ k → ∀ D,P k D → avoidsFlat r D) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    prob q T (fun D => P D.card D) ≤ prob q T (fun D => D.card< upperIndex (d-r) r t)-
      prob q T (fun D => D.card< lowerIndex (d-r) r t)+lowerLoss r t/ε^2+upperLoss r t+
      (m*(1-q)+m^2)/(2:ℝ)^d := by
  obtain ⟨n,eq⟩ : ∃ n,n+r=d := ⟨d-r,Nat.sub_add_cancel room⟩
  subst d
  simp only [Nat.add_sub_cancel] at space early late ⊢
  exact marked_comparison n t hr space lo hi ep P early late

theorem physical_comparison (n t : ℕ) {r : ℕ} (hr : 0< r) (room : r< n+2)
    (space : t≤⌊slope r*((n+2-r:ℕ):ℝ)⌋₊) (p : Set.Icc (0:ℝ) 1) {ε : ℝ}
    (ep : 0<ε) (live : 1≤ hole_mean n p) (tiny : budget n p≤1/1024)
    (P : ℕ → Finset (Cube (n+2)) → Prop)
    (early : ∀ k,k< lowerIndex (n+2-r) r t → ∀ D,P k D → inaccurate (n+2-r) r k ε D)
    (late : ∀ k,upperIndex (n+2-r) r t≤ k → ∀ D,P k D → avoidsFlat r D) :
    tracking n p (fun D => P D.card D)≤
      below (vacancy n p) n (upperIndex (n+2-r) r t)-below (vacancy n p) n (lowerIndex (n+2-r) r t)+
      lowerLoss r t/ε^2+upperLoss r t+transferError n p := by
  let q := mark n p
  let m := hole_mean n p
  let e := (m*(1-(q:ℝ))+m^2)/(2:ℝ)^(n+2)
  have b := dimension_comparison (n+2) t hr room.le space q.2.1 q.2.2 ep P early late
  change prob (vacancy n p) (sites n) (fun D => P D.card D)≤
    below (vacancy n p) n (upperIndex (n+2-r) r t)-below (vacancy n p) n (lowerIndex (n+2-r) r t)+lowerLoss r t/ε^2+upperLoss r t+e at b
  have h := (abs_le.mp (physical_discrepancy p.2.1 p.2.2 live tiny (fun D => P D.card D))).2
  change tracking n p (fun D => P D.card D)≤_+(e+32*sqrt (budget n p))
  linarith

theorem critical_comparison {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x ε : ℝ} (ep : 0<ε)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (P : (n k : ℕ) → Finset (Cube (n+2)) → Prop)
    (hypotheses : ∀ᶠ t : ℕ in atTop,∀ᶠ n : ℕ in atTop,t≤⌊slope r*((n+2-r:ℕ):ℝ)⌋₊ →
      (∀ k,k< lowerIndex (n+2-r) r t → ∀ D,P n k D → inaccurate (n+2-r) r k ε D) ∧
      (∀ k,upperIndex (n+2-r) r t≤ k → ∀ D,P n k D → avoidsFlat r D)) :
    Tendsto (fun n => tracking n (p n) (fun D => P n D.card D)) atTop (𝓝 0) := by
  have cap := linear_cap hr center
  have hc : 0≤2*slope r := mul_nonneg (by norm_num) (slope_pos hr).le
  obtain ⟨small,err,_,b⟩ := linear_mark_budget p hc cap
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 1
  have transfer := transfer_decay p hc cap
  have loss := (((tail_decay hr).1.div_const (ε^2)).add (tail_decay hr).2)
  rw [zero_div,zero_add] at loss
  rw [Metric.tendsto_nhds]
  intro δ dp
  have pos : 0<δ/3 := by linarith
  obtain ⟨t,ht,gates⟩ := ((loss.eventually (gt_mem_nhds pos)).and hypotheses).exists
  have cuts := index_bounds hr t
  have low := sparse_cut_limit p (fun n => lowerIndex (n+2-r) r t) (flatTarget r) (target_pos hr) (target_grows hr) center
    (cuts.mono fun _ hn => hn.1) small err
  have high := sparse_cut_limit p (fun n => upperIndex (n+2-r) r t) (flatTarget r) (target_pos hr) (target_grows hr) center
    (cuts.mono fun _ hn => hn.2) small err
  have mid := high.sub low
  rw [sub_self] at mid
  filter_upwards [index_room hr t,live,b.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024)),
    transfer.eventually (gt_mem_nhds pos),mid.eventually (gt_mem_nhds pos),gates] with n space m tiny e middle admission
  obtain ⟨early,late⟩ := admission space.2
  have bound := physical_comparison n t hr space.1 space.2 (p n) ep m tiny.le (P n) early late
  change below (vacancy n (p n)) n (upperIndex (n+2-r) r t)-below (vacancy n (p n)) n (lowerIndex (n+2-r) r t)<δ/3 at middle
  change lowerLoss r t/ε^2+upperLoss r t<δ/3 at ht
  change transferError n (p n)<δ/3 at e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤ tracking n (p n) (fun D => P n D.card D) from (prob_unit (p n).2.1 (p n).2.2 _ _).1)]
  linarith

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.dimension_comparison
#print axioms Green51AffineCountConcentration.physical_comparison
#print axioms Green51AffineCountConcentration.critical_comparison
