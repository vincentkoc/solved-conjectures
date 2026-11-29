import Green51ShiftedCentralLayers
import Green51MonotoneDistanceCapacity
import Green51HammingCenterMass

/-! # The exact leading loss in the fixed-width binomial tail -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Filter Real Green51HammingCapacity Green51Hyperplane
open scoped Topology

theorem middle_partition {m : ℕ} (pos : 0 < m) :
    2*ballSum (2*m) m + (2*m).choose m = 2^(2*m) := by
  have id := middle_identity (n:=2*m) (r:=m-1) (d:=1) (by omega)
  have mid : Ico (m-1+1) (2*m-(m-1)) = {m} := by ext i; simp only [mem_Ico,mem_singleton]; omega
  rw [Green50HammingDensity.ball_count,mid,sum_singleton,show m-1+1=m by omega] at id
  exact id

noncomputable def scaledDeficit (h m : ℕ) : ℝ :=
  sqrt (2*(m:ℝ)) * (1/2 - (ballSum (2*m) (m-h):ℝ)/2^(2*m))

theorem centered_zero {m : ℕ} (pos : 0 < m) :
    scaledDeficit 0 m = sqrt (2*(m:ℝ))*halfLayer m := by
  have id : 2*(ballSum (2*m) m:ℝ) + ((2*m).choose m:ℝ) = (2:ℝ)^(2*m) := by
    exact_mod_cast middle_partition pos
  unfold scaledDeficit halfLayer
  rw [Nat.sub_zero]
  congr 1
  field_simp
  linarith

theorem deficit_step {m h : ℕ} (room : h < m) :
    scaledDeficit (h+1) m = scaledDeficit h m + scaledLayer (h+1) m := by
  have sub : m-(h+1)+1=m-h := by omega
  have id := ball_succ (2*m) (m-(h+1))
  rw [sub] at id
  have real := congrArg (Nat.cast : ℕ→ℝ) id
  push_cast at real
  unfold scaledDeficit scaledLayer
  rw [real]
  ring

theorem shifted_ball_limit (h : ℕ) :
    Tendsto (scaledDeficit h) atTop (𝓝 ((2*(h:ℝ)+1)/sqrt (2*π))) := by
  induction h with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add]
    apply wallis_scaled.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm using (centered_zero hm).symm
  | succ h ih =>
    have t := ih.add (offset_scaled (h+1))
    convert! t.congr' (f₂:=scaledDeficit (h+1)) (by
      filter_upwards [eventually_gt_atTop h] with m hm using (deficit_step hm).symm) using 1
    push_cast
    ring

theorem volume_below (h : ℕ) {c : ℝ} (cut : c < (2*(h:ℝ)+1)/sqrt (2*π)) :
    ∀ᶠ m : ℕ in atTop, (ballSum (2*m) (m-h):ℝ) / (2:ℝ)^(2*m) <
        1/2-c/sqrt (2*(m:ℝ)) := by
  filter_upwards [(shifted_ball_limit h).eventually (lt_mem_nhds cut),eventually_gt_atTop 0]
    with m bound hm
  have pos : 0 < sqrt (2*(m:ℝ)) := by positivity
  have lhs : c/sqrt (2*(m:ℝ)) < 1/2 - (ballSum (2*m) (m-h):ℝ)/(2:ℝ)^(2*m) :=
    (div_lt_iff₀ pos).mpr (by simpa only [scaledDeficit,mul_comm] using bound)
  linarith

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.middle_partition
#print axioms Green51SymmetricLayers.scaledDeficit
#print axioms Green51SymmetricLayers.centered_zero
#print axioms Green51SymmetricLayers.deficit_step
#print axioms Green51SymmetricLayers.shifted_ball_limit
#print axioms Green51SymmetricLayers.volume_below
