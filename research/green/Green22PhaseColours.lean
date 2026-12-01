import Green22CharacterHeight

/-! # Finite colours for separated complex phases -/

open Green22IntegerLogSpacing Green22QuantitativeCharacters Green22DirichletShifts

namespace Green22PhaseColours

noncomputable def wave (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

@[simp] theorem norm_wave (s : ℝ) : ‖wave s‖ = 1 := by simp [wave]

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave, add_mul, Complex.exp_add]

theorem phase_eq (u t : ℝ) : phase u t = wave (t*u) := by
  unfold wave phase
  rw [Complex.ofReal_mul]
  congr 1
  ring

theorem wave_small {s : ℝ} (h : |s| ≤ 1) : ‖wave s - 1‖ ≤ 2*|s| := by
  have hh : ‖(s:ℂ)*Complex.I‖ = |s| := by simp
  simpa [wave, hh] using Complex.norm_exp_sub_one_le (x := (s:ℂ)*Complex.I) (hh.trans_le h)

theorem wave_far {s : ℝ} (hl : Real.pi/2 ≤ s) (hu : s ≤ Real.pi + Real.pi/2) :
    (4/3:ℝ) ≤ ‖wave s - 1‖ := by
  have h : (wave s).re ≤ 0 := Complex.exp_ofReal_mul_I_re s ▸ Real.cos_nonpos_of_pi_div_two_le_of_le hl hu
  have hnorm := Complex.normSq_eq_norm_sq (wave s)
  have hd := Complex.normSq_eq_norm_sq (wave s - 1)
  simp only [Complex.normSq_apply, norm_wave, one_pow, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, sub_zero] at hnorm hd
  nlinarith [norm_nonneg (wave s - 1)]

noncomputable def bin (x : ℝ) : ℕ := ⌊2*(x+1)⌋₊

noncomputable def colour (z : ℂ) : ℕ × ℕ := (bin z.re, bin z.im)

theorem bin_bound {x : ℝ} (h : x ≤ 1) : bin x < 5 := by
  apply Nat.lt_succ_of_le
  exact Nat.floor_le_of_le (by push_cast; linarith)

theorem colour_bound {z : ℂ} (h : ‖z‖ = 1) : (colour z).1 < 5 ∧ (colour z).2 < 5 :=
  ⟨bin_bound ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq h)),
    bin_bound ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq h))⟩

theorem bin_close {x y : ℝ} (hx : -1 ≤ x) (hy : -1 ≤ y) (h : bin x = bin y) :
    |x-y| ≤ 1/2 := by
  unfold bin at h
  have h1 := Nat.floor_le (show 0 ≤ 2*(x+1) by linarith)
  have h2 := Nat.floor_le (show 0 ≤ 2*(y+1) by linarith)
  have h3 := Nat.lt_floor_add_one (2*(x+1))
  have h4 := Nat.lt_floor_add_one (2*(y+1))
  rw [h] at h1 h3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem colour_close {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : colour z = colour w) :
    ‖z-w‖ ≤ 1 := by
  have bounds (u : ℂ) (hu : ‖u‖=1) : -1 ≤ u.re ∧ -1 ≤ u.im :=
    ⟨(abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hu)).1,
     (abs_le.mp ((Complex.abs_im_le_norm _).trans_eq hu)).1⟩
  have hr := bin_close (bounds z hz).1 (bounds w hw).1 (congrArg Prod.fst h)
  have hi := bin_close (bounds z hz).2 (bounds w hw).2 (congrArg Prod.snd h)
  have hh := Complex.normSq_eq_norm_sq (z-w)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hh
  have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hr' hi'
  nlinarith

theorem norm_wave_difference (u v : ℝ) : ‖wave u-wave v‖ = ‖wave (u-v)-1‖ := by
  have h : wave u - wave v = (wave (u-v)-1) * wave v := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [h,norm_mul,norm_wave,mul_one]

#print axioms colour_close
#print axioms wave_far
end Green22PhaseColours
