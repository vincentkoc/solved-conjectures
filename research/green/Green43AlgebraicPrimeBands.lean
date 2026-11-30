import Mathlib.NumberTheory.Chebyshev

/-! # Logarithmic prime weight in multiplicative bands -/

namespace Green43AlgebraicPrimeBands

open Filter Finset Real Chebyshev
open scoped Classical Topology

theorem eventual_theta_lower : ∀ᶠ x : ℝ in atTop, x * log 2 / 2 ≤ theta x := by
  let c : ℝ := log 2 / 16
  have hc : 0 < c := div_pos (log_pos (by norm_num)) (by norm_num)
  have a := Real.isLittleO_log_id_atTop.bound hc
  have b := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound hc
  filter_upwards [eventually_ge_atTop (8 : ℝ), a, b] with x hx ha hb
  have hx0 : 0 ≤ x := by linarith
  have lx := log_nonneg (by linarith : 1 ≤ x)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg lx, abs_of_nonneg hx0] at ha
  rw [← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg x), Real.norm_of_nonneg lx] at hb
  have sq := mul_le_mul_of_nonneg_left hb (sqrt_nonneg x)
  rw [← mul_assoc, mul_comm (√x) c, mul_assoc, mul_self_sqrt hx0] at sq
  have add : log (x + 2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) (by linarith : x ≠ 0)]
    apply log_le_log <;> linarith
  have main := theta_ge' (by linarith : 1 ≤ x)
  dsimp [c] at ha sq
  nlinarith [mul_nonneg (by linarith : 0 ≤ x-8) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

noncomputable def band (x y : ℝ) : Finset ℕ := (⌊y⌋₊).primesLE \ (⌊x⌋₊).primesLE

theorem mem_band {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ band x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  change (p ∈ (⌊y⌋₊).primesLE \ (⌊x⌋₊).primesLE) ↔ _
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff hy,
    Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨hi,pr⟩,out⟩
    exact ⟨pr,lt_of_not_ge fun h => out ⟨h,pr⟩,hi⟩
  · rintro ⟨pr,h,hi⟩
    exact ⟨⟨hi,pr⟩,fun t => h.not_ge t.1⟩

theorem band_theta {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ band x y, log p = theta y - theta x := by
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, eq_sub_iff_add_eq]
  apply sum_sdiff
  intro p hp
  have z := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨z.1.trans (Nat.floor_mono h),z.2⟩

/-- Every sufficiently large factor-eight band contributes a fixed amount. -/
theorem octaves : ∀ᶠ x : ℝ in atTop, log 2 / 4 ≤ ∑ p ∈ band x (8*x), log p / p := by
  have tend : Tendsto (fun x : ℝ => 8*x) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
  filter_upwards [eventually_ge_atTop (1 : ℝ), tend.eventually eventual_theta_lower] with x hx hθ
  have xp : 0 < x := by linarith
  have lower := theta_le_log4_mul_x xp.le
  have four : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]; norm_num
  rw [four] at lower
  have hsum : x * (2 * log 2) ≤ ∑ p ∈ band x (8*x), log p := by
    rw [band_theta (by linarith : x ≤ 8*x)]
    linarith
  calc
    _ ≤ (∑ p ∈ band x (8*x), log p) / (8*x) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ = _ := Finset.sum_div ..
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pr,_,hi⟩ := (mem_band xp.le (by positivity)).mp hp
      exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast pr.one_le)) (by exact_mod_cast pr.pos) hi

end Green43AlgebraicPrimeBands

#print axioms Green43AlgebraicPrimeBands.eventual_theta_lower
#print axioms Green43AlgebraicPrimeBands.band
#print axioms Green43AlgebraicPrimeBands.mem_band
#print axioms Green43AlgebraicPrimeBands.band_theta
#print axioms Green43AlgebraicPrimeBands.octaves
