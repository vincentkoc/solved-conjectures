import Green51FixedSupercriticalDensity

/-! # From a rational odd-girth bound to exact coset dimension -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51RankDensity
open Green51Hyperplane Filter Real

/-- A finite odd-girth condition guaranteeing two linear coordinates avoiding zero. -/
def RankBound (a B m : ℕ) : Prop :=
  ∀ n g : ℕ, 0<g → a * n + B < m * g → ∀ D : Finset (𝔽₂ n),
    (∀ R ⊆ D, Odd R.card → (∑ x ∈ R, x)=0 → g≤R.card) →
      ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0

theorem kernel_above {a B m : ℕ} (law : RankBound a B m) (s n : ℕ) (rank : a * n + B < m * (2 * (s + 1) + 1))
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A := by
  classical
  let D := (A + A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  obtain ⟨f, nz⟩ := law n (2 * (s + 1) + 1) (by omega) rank D short
  exact ⟨f, fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

theorem exact_interval {a B m : ℕ} (law : RankBound a B m) (s n : ℕ) (hn : 2 ≤ n) (rank : a * n + B < m * (2 * (s + 1) + 1))
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  have one : α ≤ 1 := by
    apply upper.trans
    change 1 / 2 - halfLayer (n / 2) ≤ 1
    linarith [halfLayer_pos (n / 2)]
  have no := mt (guaranteed_hyperplane_iff hn one).mp (not_lt_of_ge upper)
  have low := guaranteed_lower_of_two_coordinates (n := n) one (fun A ha =>
    kernel_above law s n rank A (lower.trans_le ha))
  omega

theorem shifted_value {a B m : ℕ} (law : RankBound a B m) {s n : ℕ} (rank : a * n + B < m * (2 * (s + 1) + 1)) (hn : 2 ≤ n) {x : ℝ}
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
  apply exact_interval law s n hn rank
  · simp only [threshold, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith
  · change _ ≤ 1 / 2 - halfLayer (n / 2)
    linarith


theorem fractional_shift {a B m : ℕ} (law : RankBound a B m) (hm : 0 < m) {b : ℝ}
    (low : (a : ℝ) / m < b) (high : b < 1) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √(b * n)) = n - 2 := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop ((2 * B + 3) / (b - (a : ℝ) / m)), top.eventually_ge_atTop (1 / (1 - b)),
    eventually_ge_atTop (2 : ℕ)] with n big bound hn
  let t := a * n / (2 * m)
  let s := t + B + 1
  have htm : a * n < 2 * m * (t + 1) := Nat.lt_mul_div_succ _ (by omega)
  have positive : B ≤ m * B := Nat.le_mul_of_pos_left B hm
  have lower : a * n + B < m * (2 * (s + 1) + 1) := by dsimp only [s]; nlinarith only [htm, positive, hm]
  apply shifted_value law lower hn
  · have wNat : t * (2 * m) ≤ a * n := Nat.div_mul_le_self _ _
    have w : (t : ℝ) * (2 * m) ≤ (a : ℝ) * n := by exact_mod_cast wNat
    have mr : (0 : ℝ) < m := by exact_mod_cast hm
    have scaled : 2 * (t : ℝ) ≤ (a : ℝ) / m * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ mr]
      linarith only [w]
    have margin := (div_le_iff₀ (sub_pos.mpr low)).mp big
    simp only [s, Nat.cast_add, Nat.cast_one]
    linarith only [scaled, margin]
  · have w : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have margin := (div_le_iff₀ (by linarith : 0 < 1 - b)).mp bound
    linarith only [w, margin]

theorem fixed_coefficient {a B m : ℕ} (law : RankBound a B m) (ha : 0 < a) (hm : 0 < m) {c : ℝ} (hc : 0 < c) (lower : 1 < 2 * π * c^2) (upper : 2 * π * c^2 < (m : ℝ) / a) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 := by
  let b := 1 / (2 * π * c^2)
  have pos : 0 < 2 * π * c^2 := by positivity
  have ar : (0 : ℝ) < a := by exact_mod_cast ha
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have low : (a : ℝ) / m < b := by
    rw [div_lt_iff₀ mr, show b=1 / (2 * π * c^2) from rfl, div_mul_eq_mul_div, one_mul, lt_div_iff₀ pos]
    linarith only [(lt_div_iff₀ ar).mp upper]
  have high : b < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have root : √b = 1 / (√(2 * π) * c) := by
    dsimp [b]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  filter_upwards [fractional_shift law hm low high, eventually_ge_atTop (1 : ℕ)] with n exactValue hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp : 0 < √(2 * π) := by positivity
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have eq : (1 / √(2 * π)) / √(b * n) = c / √(n : ℝ) := by
    rw [Real.sqrt_mul bp, root]
    field_simp
  rwa [eq] at exactValue


end Green51RankDensity
#print axioms Green51RankDensity.RankBound
#print axioms Green51RankDensity.kernel_above
#print axioms Green51RankDensity.exact_interval
#print axioms Green51RankDensity.shifted_value
#print axioms Green51RankDensity.fractional_shift
#print axioms Green51RankDensity.fixed_coefficient
