import Erdos722JointUnmarkedClassLevels

/-! # The piecewise linear profile of the unmarked residual rank -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyMultiplicity Filter
open scoped Topology
noncomputable section

def profile (x y : ℝ) : ℝ := max 0 (min y (3*(1-x)-2*y))

theorem scaled_sub (a b d : ℕ) :
    ((a-b:ℕ):ℝ)/d=max 0 ((a:ℝ)/d-(b:ℝ)/d) := by
  rw [←sub_div]
  by_cases h : b≤a
  · rw [Nat.cast_sub h,max_eq_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity))]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega))) (by positivity))]

private theorem profile_eq {x y : ℝ} (hy : 0≤y) :
    max 0 (y-3*max 0 (y-max 0 (1-x)))=profile x y := by
  unfold profile
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem scaled_residual {d : ℕ} (hd : 0<d) (k s : ℕ) :
    (residual (d-k) s:ℝ)/d=profile ((k:ℝ)/d) ((s:ℝ)/d) := by
  have hn : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [ConjugacyMultiplicity.residual,scaled_sub,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,
    scaled_sub,scaled_sub,div_self hn,profile_eq (by positivity)]

theorem profile_limit {k s : ℕ → ℕ} {x y : ℝ}
    (hk : Tendsto (fun d : ℕ => (k d:ℝ)/d) atTop (𝓝 x))
    (hs : Tendsto (fun d : ℕ => (s d:ℝ)/d) atTop (𝓝 y)) :
    Tendsto (fun d : ℕ => (residual (d-k d) (s d):ℝ)/d) atTop (𝓝 (profile x y)) := by
  apply Tendsto.congr' _ ((tendsto_const_nhds (x:=(0:ℝ))).max
    (hs.min (((tendsto_const_nhds (x:=(3:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hk)).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).mul hs))))
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (scaled_residual hd (k d) (s d)).symm

#print axioms scaled_sub
#print axioms scaled_residual
#print axioms profile_limit
end
end Erdos722.UnmarkedClassLaw
