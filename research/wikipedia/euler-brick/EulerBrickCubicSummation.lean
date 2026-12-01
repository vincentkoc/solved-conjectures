import Mathlib

/-! Quadratic input growth gives a cubic lower bound for the running sum. -/

open Finset Filter Real
open scoped Topology
namespace EulerBrick.Height

private theorem sum_squares (n : ℕ) :
    ∑ k ∈ range n, (k:ℝ)^2=(n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem square_mean : Tendsto (fun n : ℕ => (∑ k ∈ range n, (k:ℝ)^2)/(n:ℝ)^3)
    atTop (𝓝 (1/3)) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub inv).mul ((tendsto_const_nhds (x:=(2:ℝ))).sub inv)
  have lim := h.div_const 6
  norm_num at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  rw [sum_squares]
  field_simp

theorem prefix_lower {f : ℕ → ℝ} {A c : ℝ}
    (limit : Tendsto (fun n : ℕ => f n/(n:ℝ)^2) atTop (𝓝 A)) (hc : 3*c<A) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^3 < ∑ k ∈ range n, f k := by
  obtain ⟨b,above,below⟩ := exists_between hc
  obtain ⟨M,hm⟩ := eventually_atTop.mp (limit.eventually_const_lt below)
  let m := M+1
  let B := b*(∑ k ∈ range m, (k:ℝ)^2) - ∑ k ∈ range m, f k
  have bound (n : ℕ) (hn : m≤n) : b*(∑ k ∈ range n, (k:ℝ)^2) - B ≤ ∑ k ∈ range n, f k := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [B]; linarith
    | succ n hn ih =>
      have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [m] at hn; omega)
      have asym := (lt_div_iff₀ (sq_pos_of_pos pos)).mp (hm n (by dsimp [m] at hn; omega))
      rw [sum_range_succ,sum_range_succ]
      linarith only [asym,ih]
  have large : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => B/(n:ℝ)^3) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
  have ratio := (square_mean.const_mul b).sub small
  have cut := ratio.eventually_const_lt (show c < b*(1/3)-0 by linarith only [above])
  filter_upwards [cut,eventually_ge_atTop m] with n hn ge
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [m] at ge; omega)
  change c < b*((∑ k ∈ range n, (k:ℝ)^2)/(n:ℝ)^3)-B/(n:ℝ)^3 at hn
  rw [←mul_div_assoc,←sub_div] at hn
  exact ((lt_div_iff₀ (pow_pos pos 3)).mp hn).trans_le (bound n ge)

#print axioms EulerBrick.Height.prefix_lower
end EulerBrick.Height
