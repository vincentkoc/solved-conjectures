import HallSquareWindowRealizations

/-! The complete finite accumulation spectrum of the original signed Hall gaps in square windows. -/
open Filter
open scoped Topology
namespace Hall.NearSquareGaps

/-- A subsequential limit along square windows, with exact square-cube coincidences excluded. -/
def WindowLimit (L : ℝ) : Prop :=
  ∃ a x y : ℕ → ℤ, Tendsto a atTop atTop ∧
    (∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2) ∧
    (∀ᶠ n in atTop, (y n)^2 ≠ (x n)^3) ∧
    Tendsto (fun n => (((y n)^2-(x n)^3 : ℤ) : ℝ)/(|x n| : ℝ)^(3/4 : ℝ)) atTop (𝓝 L)

private theorem value_sq (k : ℤ) (hk : 0 < k) : 27*limitValue k^2=8*(k : ℝ)^3 := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold limitValue scale
  rw [abs_of_pos hk,div_pow,Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

private theorem value_neg (k : ℤ) : limitValue (-k) = -limitValue k := by
  unfold limitValue
  rw [abs_neg,Int.cast_neg]
  ring

theorem window_limit_iff (L : ℝ) :
    WindowLimit L ↔ ∃ k : ℤ, 0 < k ∧ 27*L^2=8*(k : ℝ)^3 := by
  constructor
  · rintro ⟨a,x,y,ha,hw,hn,lim⟩
    exact original_limit a x y L ha hw hn lim
  · rintro ⟨k,hk,hL⟩
    have sq : L^2=limitValue k^2 := by linarith only [hL,value_sq k hk]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with he|he
    · rw [he]
      exact realizes_level _ hk.ne'
    · rw [he,← value_neg]
      exact realizes_level _ (neg_ne_zero.mpr hk.ne')

theorem first_levels :
    WindowLimit (Real.sqrt (8/27)) ∧ WindowLimit (-Real.sqrt (8/27)) ∧
      ∀ L, WindowLimit L → Real.sqrt (8/27) ≤ |L| := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8/27)
  constructor
  · exact (window_limit_iff _).mpr ⟨1,by decide,by push_cast; linarith⟩
  constructor
  · exact (window_limit_iff _).mpr ⟨1,by decide,by rw [neg_sq]; push_cast; linarith⟩
  · intro L hL
    obtain ⟨k,hk,h⟩ := (window_limit_iff _).mp hL
    have big : (1 : ℝ) ≤ (k : ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    by_contra! small
    have lt := pow_lt_pow_left₀ small (abs_nonneg L) (by decide : 2 ≠ 0)
    rw [sq_abs] at lt
    linarith

/-- The pinned Hall inequality with its original strict comparison on this set of inputs. -/
theorem hall_on_window (x y : ℤ) (hne : y^2 ≠ x^3)
    (near : ∃ a : ℤ, 4 ≤ a ∧ 100*|x-a^2|^3 ≤ a^2) :
    |y^2-x^3| > (1/200 : ℝ)*(|x| : ℝ)^(2:ℝ)⁻¹ := by
  obtain ⟨a,ha,hw⟩ := near
  have bound := quarter_power_window a x y ha hw hne
  have off := (abs_le.mp (offset_le a (x-a^2) ha hw)).1
  have hx : 1 < x := by nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-4 by omega)]
  have hxR : 1 < (|x| : ℝ) := by
    rw [abs_of_pos (show 0 < (x : ℝ) by exact_mod_cast (by omega : 0 < x))]
    exact_mod_cast hx
  have powlt := Real.rpow_lt_rpow_of_exponent_lt hxR (by norm_num : (2:ℝ)⁻¹ < 3/4)
  push_cast
  linarith

#print axioms Hall.NearSquareGaps.hall_on_window

#print axioms Hall.NearSquareGaps.window_limit_iff
#print axioms Hall.NearSquareGaps.first_levels
end Hall.NearSquareGaps
