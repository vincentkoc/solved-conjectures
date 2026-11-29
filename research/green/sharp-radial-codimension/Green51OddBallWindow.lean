import Green51OddCentralStaircase
import Green51RadialGaussianWindow

/-! # Odd-dimensional Hamming balls give the intermediate density cutoffs -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Filter Real Green53ParityThreshold Green51SymmetricLayers
open scoped Topology Pointwise Classical

noncomputable def oddScaled (u m : ℕ) : ℝ := sqrt (2 * (m:ℝ)) * (1/2 - (ballSum (2 * m + 1) (m - (u + 1) + 1):ℝ)/(2:ℝ)^(2 * m + 1))

theorem odd_scaled_deficit {m u : ℕ} (large : u < m) :
    oddScaled u m = (scaledDeficit u m + scaledDeficit (u + 1) m)/2 := by
  have ht := pascal_ball (2 * m) (m - (u + 1))
  rw [show m - (u + 1) + 1 = m - u by omega] at ht
  unfold oddScaled scaledDeficit
  rw [show m - (u + 1) + 1 = m - u by omega,ht,Nat.cast_add,pow_succ]
  ring

theorem odd_ball_limit (u : ℕ) : Tendsto (oddScaled u) atTop (𝓝 ((2 * (u:ℝ) + 2)/sqrt (2*π))) := by
  have t := ((shifted_ball_limit u).add (shifted_ball_limit (u + 1))).div_const 2
  convert! t.congr' (f₂:=oddScaled u) (by
    filter_upwards [eventually_gt_atTop u] with m hm using (odd_scaled_deficit hm).symm) using 1
  push_cast
  ring

theorem even_budget_ranks (u : ℕ) {c : ℝ} (pos : 0 ≤ c) (cut : c < (2 * (u:ℝ) + 2)/sqrt (2*π)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₂ n), PermutationInvariant A →
      1/2 - c/sqrt (n:ℝ) < (A.dens:ℝ) →
      n ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) + 2 * (u + 1) := by
  let h := u + 1
  have hp : 0 < h := by dsimp [h]; omega
  have cutE : c < (2 * (h:ℝ) + 1)/sqrt (2*π) := by
    dsimp [h]; push_cast
    apply cut.trans
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    linarith
  obtain ⟨N,eN⟩ := eventually_atTop.mp (volume_below h cutE)
  obtain ⟨Q,oQ⟩ := eventually_atTop.mp ((odd_ball_limit u).eventually (lt_mem_nhds cut))
  filter_upwards [eventually_ge_atTop (2 * (N + Q + 8 * (u + 2)^2 + 5 * h + 4))] with n hn
  let m := n/2
  have far : N + Q + 8 * (u + 2)^2 + 5 * h + 4 ≤ m := by dsimp [m]; omega
  have big : 8 * (u + 2)^2 ≤ 2 * m + 1 := by omega
  have mp : 0 < m := by omega
  have shape : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
  rcases shape with eq|eq
  · rw [eq]
    intro A inv dense
    have v := eN m (by omega)
    have b := threshold_transfer (b:=0) mp pos v A (by simpa using dense)
    simp only [pow_zero,one_mul] at b
    have row : evenCapacity (2 * m) (m - h) = ballSum (2 * m) (m - h) := by
      rw [evenCapacity,show 2 * m + 1 - 3 * (m - h) = 0 by omega]; simp [ballSum,totalWeight]
    rw [← row] at b
    have rank := even_symmetric_rank (show m - h < m by omega) inv b
    dsimp [h] at *
    omega
  · rw [eq]
    intro A inv dense
    have v := oQ m (by omega)
    have rpos : 0 < sqrt (2 * (m:ℝ)) := by positivity
    have cmp : sqrt (2 * (m:ℝ)) ≤ sqrt (2 * m + 1:ℕ) := sqrt_le_sqrt (by push_cast; linarith)
    have le := div_le_div_of_nonneg_left pos rpos cmp
    have cv : c/sqrt (2 * (m:ℝ)) < 1/2 - (ballSum (2 * m + 1) (m - h + 1):ℝ)/(2:ℝ)^(2 * m + 1) :=
      (div_lt_iff₀ rpos).mpr (by simpa only [oddScaled,h,mul_comm] using v)
    rw [cube_density] at dense
    have smaller : (ballSum (2 * m + 1) (m - h + 1):ℝ)/(2:ℝ)^(2 * m + 1) < (A.card:ℝ)/(2:ℝ)^(2 * m + 1) := by
      linarith
    have size : ballSum (2 * m + 1) (m - h + 1) < A.card := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp smaller
    have rank := odd_ball_rank (u:=u) (s:=m - h) (by dsimp [h]; omega) big (by dsimp [h] at *; omega) inv size
    dsimp [h] at *
    omega

end Green51RadialBoundary

#print axioms Green51RadialBoundary.odd_scaled_deficit
#print axioms Green51RadialBoundary.odd_ball_limit
#print axioms Green51RadialBoundary.even_budget_ranks
