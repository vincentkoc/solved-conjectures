import Green51DensityTimeSharing
import Mathlib.Analysis.Convex.Continuous

/-! # Convexity and continuity of the limiting dimension -/

open scoped Pointwise

open Set Filter Topology
namespace Green51ExponentialDensityRate

theorem rate_convex : ConvexOn ℝ (Ici 0) dimension_rate := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb total
  change dimension_rate (a*x+b*y)≤a*dimension_rate x+b*dimension_rate y
  rcases eq_or_lt_of_le ha with az|ap
  · have bz : b=1 := by linarith
    simp [←az,bz]
  rcases eq_or_lt_of_le hb with bz|bp
  · have az : a=1 := by linarith
    simp [←bz,az]
  rcases le_total x y with xy|yx
  · have eqn : a=1-b := by linarith
    rw [eqn]
    exact sharing_bound hx xy bp (by linarith)
  · have eqn : b=1-a := by linarith
    rw [eqn,add_comm (a*x),add_comm (a*dimension_rate x)]
    exact sharing_bound hy yx ap (by linarith)

theorem rate_continuous {h : ℝ} (pos : 0<h) : ContinuousAt dimension_rate h := by
  have C : ContinuousOn dimension_rate (Ioi 0) := (rate_convex.subset Ioi_subset_Ici_self (convex_Ioi _)).continuousOn isOpen_Ioi
  exact (C h pos).continuousAt (Ioi_mem_nhds pos)

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.rate_convex
#print axioms Green51ExponentialDensityRate.rate_continuous
