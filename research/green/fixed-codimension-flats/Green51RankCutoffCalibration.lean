import Green51RoundedFlatThresholds
import Green51GrowingCountScales
import Green51CriticalVacancyScale

/-! # Bounded rounding errors at the ambient-dimension threshold -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GaussianPlaneWindow
open scoped Topology

noncomputable def flatTarget (r n : ℕ) := slope r*dimension n

theorem target_pos {r : ℕ} (hr : 0< r) (n : ℕ) : 0< flatTarget r n :=
  mul_pos (slope_pos hr) (by unfold dimension;positivity)

theorem target_grows {r : ℕ} (hr : 0< r) : Tendsto (flatTarget r) atTop atTop :=
  tendsto_const_nhds.pos_mul_atTop (slope_pos hr) dimension_grows

theorem index_room {r : ℕ} (hr : 0< r) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop,r< n+2 ∧ t≤⌊slope r*((n+2-r:ℕ):ℝ)⌋₊ := by
  have bound := (target_grows hr).eventually_ge_atTop ((t:ℝ)+slope r*r)
  filter_upwards [eventually_ge_atTop r,bound] with n room h
  refine ⟨by omega,Nat.le_floor ?_⟩
  have id : (n:ℝ)+2-r=(n+2-r:ℕ) := by rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
  rw [←id]
  change _≤ slope r*((n:ℝ)+2) at h
  linarith

theorem index_bounds {r : ℕ} (hr : 0< r) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop,|(lowerIndex (n+2-r) r t:ℝ)-flatTarget r n|≤ slope r*r+t+1 ∧
      |(upperIndex (n+2-r) r t:ℝ)-flatTarget r n|≤ slope r*r+t+1 := by
  filter_upwards [index_room hr t] with n h
  have b := cut_distance (n:=n+2-r) hr h.2
  have eq : ((n+2-r:ℕ):ℝ)+r=dimension n := by rw [Nat.cast_sub h.1.le,Nat.cast_add,Nat.cast_ofNat,dimension];ring
  simpa only [eq,flatTarget] using b

theorem linear_cap {r : ℕ} (hr : 0< r) {L : ℕ → ℝ} {x : ℝ}
    (center : Tendsto (fun n => (L n-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop,L n≤(2*slope r)*dimension n := by
  have rel := (center_grows (target_pos hr) (target_grows hr) center).1
  filter_upwards [rel.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with n h
  exact ((div_lt_iff₀ (target_pos hr n)).mp h).le.trans_eq (by unfold flatTarget;ring)

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.target_pos
#print axioms Green51FixedCodimensionFlats.target_grows
#print axioms Green51FixedCodimensionFlats.index_room
#print axioms Green51FixedCodimensionFlats.index_bounds
#print axioms Green51FixedCodimensionFlats.linear_cap
