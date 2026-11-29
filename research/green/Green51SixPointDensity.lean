import Green51SixPointRank
import Green51FixedSupercriticalDensity

/-! # Exact codimension two past the three-halves coefficient -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51SixBlocks
open Green51Hyperplane Filter Real

theorem kernel_above (s n : ℕ) (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1))
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A := by
  classical
  let D := (A + A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  have rk : 86430 * Module.finrank F (𝔽₂ n) + 205274 < 129646 * (2 * (s + 1) + 1) := by
    simpa [𝔽₂, 𝔽] using rank
  obtain ⟨f, nz⟩ := rank_four D (2 * (s + 1) + 1) (by omega) rk short
  exact ⟨f, fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

theorem exact_interval (s n : ℕ) (hn : 2 ≤ n) (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1))
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  have one : α ≤ 1 := by
    apply upper.trans
    change 1 / 2 - halfLayer (n / 2) ≤ 1
    linarith [halfLayer_pos (n / 2)]
  have no := mt (guaranteed_hyperplane_iff hn one).mp (not_lt_of_ge upper)
  have low := guaranteed_lower_of_two_coordinates (n := n) one (fun A ha =>
    kernel_above s n rank A (lower.trans_le ha))
  omega

theorem shifted_value {s n : ℕ} (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1)) (hn : 2 ≤ n) {x : ℝ}
    (low : 2 * (s : ℝ) + 1 ≤ x) (high : x ≤ 2 * ((n / 2 : ℕ) : ℝ)) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √x) = n - 2 := by
  let m := 2 * s + 1
  have mp : 0 < m := by dsimp [m]; omega
  have small : (m : ℝ) ≤ x := by simpa [m] using low
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast mp) small
  have layer := Green51CriticalWindow.past_odd_layer s m le_rfl
  have inv : (1 / √(2 * π)) / √x ≤ (1 / √(2 * π)) / √(m : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast mp)) (Real.sqrt_le_sqrt small)
  have upper : halfLayer (n / 2) < (1 / √(2 * π)) / √x := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr xp)).mpr
    calc
      halfLayer (n / 2) * √x ≤ √(2 * ((n / 2 : ℕ) : ℝ)) * halfLayer (n / 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt high) (halfLayer_pos _).le
      _ < _ := even_layer_strict (n / 2)
  apply exact_interval s n hn rank
  · simp only [threshold, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith
  · change _ ≤ 1 / 2 - halfLayer (n / 2)
    linarith

theorem fractional_shift {b : ℝ} (low : 86430 / 129646 < b) (high : b < 1) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √(b * n)) = n - 2 := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (3 / (b - 86430 / 129646)), top.eventually_ge_atTop (1 / (1 - b)),
    eventually_ge_atTop (2 : ℕ)] with n big bound hn
  let s := 43215 * n / 129646 + 1
  have lower : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1) := by dsimp [s]; omega
  apply shifted_value lower hn
  · have w : 129646 * ((43215 * n / 129646 : ℕ) : ℝ) ≤ 43215 * n := by
      exact_mod_cast (show 129646 * (43215 * n / 129646) ≤ 43215 * n by omega)
    have margin := (div_le_iff₀ (by linarith : 0 < b - 86430 / 129646)).mp big
    simp only [s, Nat.cast_add, Nat.cast_one]
    linarith only [w, margin]
  · have w : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have margin := (div_le_iff₀ (by linarith : 0 < 1 - b)).mp bound
    linarith only [w, margin]

theorem fixed_coefficient {c : ℝ} (hc : 0 < c) (lower : 1 < 2 * π * c^2) (upper : 2 * π * c^2 < 129646 / 86430) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 := by
  let b := 1 / (2 * π * c^2)
  have pos : 0 < 2 * π * c^2 := by positivity
  have low : 86430 / 129646 < b := (lt_div_iff₀ pos).mpr (by linarith)
  have high : b < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have root : √b = 1 / (√(2 * π) * c) := by
    dsimp [b]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  filter_upwards [fractional_shift low high, eventually_ge_atTop (1 : ℕ)] with n exactValue hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp : 0 < √(2 * π) := by positivity
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have eq : (1 / √(2 * π)) / √(b * n) = c / √(n : ℝ) := by
    rw [Real.sqrt_mul bp, root]
    field_simp
  rwa [eq] at exactValue

/-- A specific coefficient strictly beyond the closed three-halves rank bound. -/
theorem beyond_three_halves :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n
      (1 / 2 - √((3 / 2 + 1 / 100000) / (2 * π)) / √(n : ℝ)) = n - 2 := by
  have pos : 0 < (3 / 2 + 1 / 100000) / (2 * π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num

theorem dimension_262144 {α : ℝ} (lower : Green51Hyperplane.threshold 174760 < α)
    (upper : α ≤ Green51Hyperplane.threshold 262144) : Green51.guaranteedMaxCosetDim 262144 α = 262142 :=
  exact_interval 87380 262144 (by decide) (by decide) lower upper

end Green51SixBlocks
#print axioms Green51SixBlocks.kernel_above
#print axioms Green51SixBlocks.exact_interval
#print axioms Green51SixBlocks.shifted_value
#print axioms Green51SixBlocks.fractional_shift
#print axioms Green51SixBlocks.fixed_coefficient
#print axioms Green51SixBlocks.beyond_three_halves
#print axioms Green51SixBlocks.dimension_262144
