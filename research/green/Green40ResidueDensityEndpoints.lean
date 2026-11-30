import Green40FillingClassDensities

/-! # Green's two fixed-radius density functions from finitely many coefficients -/

open Finset Filter Topology Green40 Green40CapacityThresholds Green40OptimalRedundancy
  Green40ResidueLengthLimits Green40SupportingClassDensities Green40FillingClassDensities
open scoped Classical ENNReal

namespace Green40ResidueDensityEndpoints

private theorem over_residues {R : ℕ} (hR : 0 < R) {P : ℕ → Prop}
    (h : ∀ j : Fin R, ∀ᶠ k in atTop, P (j.val+R*k)) : ∀ᶠ d in atTop, P d := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_all.mpr h)
  filter_upwards [eventually_ge_atTop (K*R)] with d hd
  let j : Fin R := ⟨d%R, Nat.mod_lt _ hR⟩
  have hit := hK (d/R) ((Nat.le_div_iff_mul_le hR).mpr hd) j
  simpa only [j,Nat.mod_add_div] using hit

theorem lower_endpoint {R : ℕ} (hR : 0 < R) :
    f R = ⨅ j : Fin R, ENNReal.ofReal (classDensity R j.val) := by
  apply le_antisymm
  · apply le_iInf
    intro j
    let d := fun k => j.val+R*k
    have go := (shortest_unbounded hR).comp (class_index_tendsto hR j.val)
    have lim : Tendsto (fun k => minDensity (shortest R (d k)) R) atTop
        (𝓝 (ENNReal.ofReal (classDensity R j.val))) := by
      simpa only [supporting_value hR,d] using ENNReal.tendsto_ofReal (rate_tendsto hR j.val)
    exact (MapClusterPt.of_comp (u:=fun n => minDensity n R) go lim.mapClusterPt).liminf_le
  · apply (le_liminf_iff ..).mpr
    intro y hy
    have ev : ∀ᶠ d in atTop, y < ENNReal.ofReal (rate R d) := by
      apply over_residues hR
      intro j
      exact (ENNReal.tendsto_ofReal (rate_tendsto hR j.val)).eventually_const_lt
        (hy.trans_le (iInf_le _ j))
    filter_upwards [(capacity_unbounded hR).eventually ev] with N hN using hN.trans_le (density_bounds hR N).1

theorem upper_endpoint {R : ℕ} (hR : 0 < R) :
    f_all R = ⨆ j : Fin R, ENNReal.ofReal (2*classDensity R j.val) := by
  apply le_antisymm
  · apply (limsup_le_iff ..).mpr
    intro y hy
    have ev : ∀ᶠ d in atTop, ENNReal.ofReal (2*rate R d) < y := by
      apply over_residues hR
      intro j
      exact (ENNReal.tendsto_ofReal ((rate_tendsto hR j.val).const_mul 2)).eventually_lt_const
        ((le_iSup _ j).trans_lt hy)
    have go := (tendsto_add_atTop_nat 1).comp (capacity_unbounded hR)
    filter_upwards [go.eventually ev] with N hN using (density_bounds hR N).2.trans_lt hN
  · apply iSup_le
    intro j
    let d := fun k => j.val+R*k
    have dt : Tendsto d atTop atTop := class_index_tendsto hR j.val
    have go := pred_tendsto.comp ((shortest_unbounded hR).comp dt)
    have lim := ENNReal.tendsto_ofReal (beforeRate_tendsto hR j.val)
    have eq : ∀ᶠ k in atTop, ENNReal.ofReal (beforeRate R (j.val+R*k)) =
        minDensity (shortest R (d k)-1) R := by
      filter_upwards [dt.eventually_ge_atTop 1] with k hk
      exact (filling_value hR hk).symm
    exact (MapClusterPt.of_comp (u:=fun n => minDensity n R) go (lim.congr' eq).mapClusterPt).le_limsup

/-- The original varying-radius question expressed entirely in finite-seed length coefficients. -/
theorem green_40_iff :
    Tendsto f atTop (𝓝 ⊤) ↔
      Tendsto (fun R => ⨅ j : Fin R, ENNReal.ofReal (classDensity R j.val)) atTop (𝓝 ⊤) :=
  tendsto_congr' ((eventually_gt_atTop 0).mono fun _r h => lower_endpoint h)

/-- The all-lengths variant with the filling-length factor two retained. -/
theorem green_40_all_n_iff :
    Tendsto f_all atTop (𝓝 ⊤) ↔
      Tendsto (fun R => ⨆ j : Fin R, ENNReal.ofReal (2*classDensity R j.val)) atTop (𝓝 ⊤) :=
  tendsto_congr' ((eventually_gt_atTop 0).mono fun _r h => upper_endpoint h)

#print axioms green_40_iff
#print axioms green_40_all_n_iff
#print axioms lower_endpoint
#print axioms upper_endpoint
end Green40ResidueDensityEndpoints
