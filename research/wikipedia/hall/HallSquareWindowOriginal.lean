import HallSquareWindowLimits

/-! Transfer the discrete gap levels to the original variable and Hall normalization. -/
open Filter
open scoped Topology
namespace Hall.NearSquareGaps

theorem scale_eq {a : ℤ} (ha : 0 ≤ a) : scale a=((a : ℝ)^2)^(3/4 : ℝ) := by
  have h : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  unfold scale
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul h,
    ← Real.rpow_natCast,← Real.rpow_mul h]
  norm_num

theorem original_scale_ratio (a x : ℕ → ℤ) (ha : Tendsto a atTop atTop)
    (hw : ∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2) :
    Tendsto (fun n => (|x n| : ℝ)^(3/4 : ℝ)/scale (a n)) atTop (𝓝 1) := by
  have haR : Tendsto (fun n => (a n : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp ha
  have sizes : ∀ᶠ n in atTop, 0 < (a n : ℝ) ∧ 0 < (x n : ℝ) ∧
      |(x n : ℝ)-(a n : ℝ)^2| ≤ a n := by
    filter_upwards [hw,ha.eventually_ge_atTop 4] with n w h
    have b := offset_le (a n) (x n-(a n)^2) h w
    have lower := (abs_le.mp b).1
    have hx : 0 < x n := by nlinarith [mul_nonneg (show 0 ≤ a n by omega) (show 0 ≤ a n-4 by omega)]
    exact ⟨by exact_mod_cast (by omega : 0 < a n),by exact_mod_cast hx,by exact_mod_cast b⟩
  let f (n : ℕ) := ((x n : ℝ)-(a n : ℝ)^2)/(a n : ℝ)
  have bdd : ∀ᶠ n in atTop, -1 ≤ f n ∧ f n ≤ 1 := by
    filter_upwards [sizes] with n h
    have bounds := abs_le.mp h.2.2
    exact ⟨(le_div_iff₀ h.1).mpr (by linarith), (div_le_iff₀ h.1).mpr (by linarith)⟩
  have err := tendsto_bdd_div_atTop_nhds_zero (bdd.mono fun _ h => h.1) (bdd.mono fun _ h => h.2) haR
  have ratio : Tendsto (fun n => (|x n| : ℝ)/(a n : ℝ)^2) atTop (𝓝 1) := by
    have aux := (tendsto_const_nhds (x := (1 : ℝ))).add err
    rw [add_zero] at aux
    apply aux.congr'
    filter_upwards [sizes] with n h
    change 1+f n/(a n : ℝ)=(|x n| : ℝ)/(a n : ℝ)^2
    rw [abs_of_pos h.2.1]
    dsimp [f]
    field_simp [h.1.ne']
    ring
  have power := ratio.rpow_const (p := (3/4 : ℝ)) (Or.inr (by norm_num))
  rw [Real.one_rpow] at power
  apply power.congr'
  filter_upwards [sizes] with n h
  rw [Real.div_rpow (abs_nonneg _) (sq_nonneg _),scale_eq (by exact_mod_cast h.1.le)]

theorem normalize_iff (a x D : ℕ → ℤ) (L : ℝ) (ha : Tendsto a atTop atTop)
    (hw : ∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2) :
    Tendsto (fun n => (D n : ℝ)/(|x n| : ℝ)^(3/4 : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun n => (D n : ℝ)/scale (a n)) atTop (𝓝 L) := by
  have ratios := original_scale_ratio a x ha hw
  have nz := ratios.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  constructor
  · intro h
    have aux := h.mul ratios
    rw [mul_one] at aux
    apply aux.congr'
    filter_upwards [nz] with n hn
    have pos := (div_ne_zero_iff.mp hn).1
    field_simp
  · intro h
    have aux := h.div ratios (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at aux
    apply aux.congr'
    filter_upwards [nz] with n hn
    change (D n : ℝ)/scale (a n)/((|x n| : ℝ)^(3/4 : ℝ)/scale (a n))=(D n : ℝ)/(|x n| : ℝ)^(3/4 : ℝ)
    have good := div_ne_zero_iff.mp hn
    field_simp [good.1,good.2]

theorem original_limit (a x y : ℕ → ℤ) (L : ℝ) (ha : Tendsto a atTop atTop)
    (hw : ∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2)
    (hne : ∀ᶠ n in atTop, (y n)^2 ≠ (x n)^3)
    (conv : Tendsto (fun n => (((y n)^2-(x n)^3 : ℤ) : ℝ)/(|x n| : ℝ)^(3/4 : ℝ))
      atTop (𝓝 L)) : ∃ k : ℤ, 0 < k ∧ 27*L^2=8*(k : ℝ)^3 :=
  level_limit a x y L ha hw hne ((normalize_iff a x _ L ha hw).mp conv)

#print axioms Hall.NearSquareGaps.original_scale_ratio
#print axioms Hall.NearSquareGaps.normalize_iff
#print axioms Hall.NearSquareGaps.original_limit
end Hall.NearSquareGaps
