import Erdos722NormalizedClassLevels
import Erdos722UnmarkedRankProfile

/-! # Bivariate local limit for uniformly counted point-group conjugacy classes -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyCensus ConjugacyMultiplicity Filter FourPoint QuadCompletion QuadSwitch
  LatinFillings MaximalMotions SlopeCensus SteinerConjugacy
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Each attainable class of full point groups receives equal mass. -/
def levelProbability {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k s : ℕ) : ℝ :=
  (Nat.card (ClassLevel hd g u k s):ℝ)/number hd g u

/-- The local limit includes sequences approaching the boundary and empty levels. -/
theorem joint_class_local_limit (g : ∀ d,Gauge d) (u : ∀ d,BlockOffsets (cubeRule d))
    {k s : ℕ → ℕ} {x y : ℝ}
    (hk : Tendsto (fun d : ℕ => (k d:ℝ)/d) atTop (𝓝 x))
    (hs : Tendsto (fun d : ℕ => (s d:ℝ)/d) atTop (𝓝 y)) :
    Tendsto (fun d : ℕ => if hd : 3≤d then (d:ℝ)^2*levelProbability hd (g d) (u d) (k d) (s d) else 0)
      atTop (𝓝 ((40/3:ℝ)*profile x y^3)) := by
  have h := ((normalized_level_limit (profile_limit hk hs)).div class_limit (by norm_num)).div_const 108
  convert h.congr' _ using 1
  · ring_nf
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have nz : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
    rw [dif_pos hd,levelProbability,actual_level,number,Nat.card_congr (conjugacyClasses hd (g d) (u d))]
    simp only [Pi.div_apply]
    field_simp

#print axioms joint_class_local_limit
end
end Erdos722.UnmarkedClassLaw
