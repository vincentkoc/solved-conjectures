import Green51TiltedProfileRounding
import Green51EmptyBinEntropyEnvelope

/-! # Finite rational mean-one laws attaining the empty-bin rate -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51TypedCoordinateMenus
namespace Green51EmptyBinFrontier
open scoped Topology

theorem cut_envelope_limit {t : ℝ} (tp : 0<t) :
    Tendsto (fun k => envelope t (∑ i∈range k,(i+1:ℝ)*layer t i)
      (1-∑ i∈range k,(i+2:ℝ)*layer t i)) atTop (𝓝 (cost t)) := by
  have hv := (tendsto_const_nhds (x:=(1:ℝ))).sub (load_cut_limit tp)
  rw [sub_sub_cancel] at hv
  rw [←envelope_at_tilt tp]
  exact envelope_limit _ _ _ _ _ (hole_cut_limit tp) hv

theorem rounded_envelope_limit {t : ℝ} (tp : 0<t) (k : ℕ) :
    Tendsto (fun W : ℕ => envelope t ((holes_units (curve_floor t k W):ℝ)/W)
      (1-(used (curve_floor t k W):ℝ)/W)) atTop
      (𝓝 (envelope t (∑ i∈range k,(i+1:ℝ)*layer t i) (1-∑ i∈range k,(i+2:ℝ)*layer t i))) := by
  have hh := normalized_limit (fun i : Fin k => layer t i.val) (fun i => i.val+1) (fun i => (layer_pos tp _).le)
  have hl := normalized_limit (fun i : Fin k => layer t i.val) (fun i => i.val+2) (fun i => (layer_pos tp _).le)
  rw [hole_weight_sum] at hh
  rw [load_weight_sum] at hl
  exact envelope_limit _ _ _ _ _ hh ((tendsto_const_nhds (x:=(1:ℝ))).sub hl)

theorem near_optimal_type {t ε : ℝ} (tp : 0<t) (ep : 0<ε) :
    ∃ (d : ℕ) (w : Fin (d+1) → ℕ),0<total_mass w ∧
      (∑ j,w j*j.val)=total_mass w ∧ proportions w (total_mass w) 0≤ share t ∧
      shape_cost w<cost t+ε := by
  obtain ⟨k,hk⟩ := ((cut_envelope_limit tp).eventually_lt_const (lt_add_of_pos_right _ ep)).exists
  obtain ⟨W,wp,hw⟩ := ((eventually_gt_atTop (0:ℕ)).and ((rounded_envelope_limit tp k).eventually_lt_const hk)).exists
  let u := curve_floor t k W
  have room : used u≤W := floor_room tp k wp
  have tot := balanced_total u room
  refine ⟨k+1,balanced_counts u W,(by rw [tot];exact wp),(balanced_mean u room).trans tot.symm,?_,?_⟩
  · rw [tot]
    change (holes_units u:ℝ)/W≤ share t
    exact floor_holes tp k wp
  · apply (balanced_tail_cap u wp t tp room ?_).trans_lt hw
    intro i
    have pos : (0:ℝ)<W := by exact_mod_cast wp
    apply (div_le_iff₀ pos).mpr
    exact Nat.floor_le (mul_nonneg (layer_pos tp i.val).le pos.le)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.cut_envelope_limit
#print axioms Green51EmptyBinFrontier.rounded_envelope_limit
#print axioms Green51EmptyBinFrontier.near_optimal_type
