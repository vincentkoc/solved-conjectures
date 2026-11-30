import Green51TruncatedPoissonLoads
import Green51RoundedProfileMass

/-! # One-sided rounding of the tilted positive multiplicities -/

open scoped Pointwise

open Finset Real Filter
namespace Green51EmptyBinFrontier
open scoped Topology

noncomputable def curve_floor (t : ℝ) (k W : ℕ) : Fin k → ℕ :=
  rounded (fun i : Fin k => layer t i.val) W

theorem hole_weight_sum (t : ℝ) (k : ℕ) :
    weighted (fun i : Fin k => layer t i.val) (fun i => i.val+1)=∑ i∈range k,(i+1:ℝ)*layer t i := by
  unfold weighted
  push_cast
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+1:ℝ)*layer t i) k

theorem load_weight_sum (t : ℝ) (k : ℕ) :
    weighted (fun i : Fin k => layer t i.val) (fun i => i.val+2)=∑ i∈range k,(i+2:ℝ)*layer t i := by
  unfold weighted
  push_cast
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+2:ℝ)*layer t i) k

theorem floor_room {t : ℝ} (tp : 0<t) (k : ℕ) {W : ℕ} (wp : 0<W) :
    used (curve_floor t k W)≤W := by
  have pos : (0:ℝ)<W := by exact_mod_cast wp
  have h := normalized_le (fun i : Fin k => layer t i.val) (fun i => i.val+2) (fun i => (layer_pos tp _).le) wp
  rw [load_weight_sum] at h
  have cap := h.trans (partial_load tp k)
  change (used (curve_floor t k W):ℝ)/W≤_ at cap
  exact_mod_cast (div_le_one pos).mp (cap.trans (by linarith [exp_pos (-t)]))

theorem floor_holes {t : ℝ} (tp : 0<t) (k : ℕ) {W : ℕ} (wp : 0<W) :
    (holes_units (curve_floor t k W):ℝ)/W≤ share t := by
  have h := normalized_le (fun i : Fin k => layer t i.val) (fun i => i.val+1) (fun i => (layer_pos tp _).le) wp
  rw [hole_weight_sum] at h
  exact h.trans (partial_hole tp k)

theorem hole_cut_limit {t : ℝ} (tp : 0<t) :
    Tendsto (fun k => ∑ i∈range k,(i+1:ℝ)*layer t i) atTop (𝓝 (share t)) :=
  (hole_series tp).tendsto_sum_nat

theorem load_cut_limit {t : ℝ} (tp : 0<t) :
    Tendsto (fun k => ∑ i∈range k,(i+2:ℝ)*layer t i) atTop (𝓝 (1-exp (-t))) :=
  (load_series tp).tendsto_sum_nat

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.curve_floor
#print axioms Green51EmptyBinFrontier.hole_weight_sum
#print axioms Green51EmptyBinFrontier.load_weight_sum
#print axioms Green51EmptyBinFrontier.floor_room
#print axioms Green51EmptyBinFrontier.floor_holes
#print axioms Green51EmptyBinFrontier.hole_cut_limit
#print axioms Green51EmptyBinFrontier.load_cut_limit
