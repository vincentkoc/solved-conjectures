import Green40HarmonicVolumeMoments

/-! # Hamming ball ratios after dividing a length into fixed proportions -/

open Filter Topology Asymptotics Green40BallVolumeGrowth Green40HarmonicVolumeMoments

namespace Green40CoveringBlockLimits

private theorem normalized_volume (R : ℕ) : Tendsto
    (fun n : ℕ => (vol R n : ℝ)/((n:ℝ)^R/R.factorial)) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one ?_).mp (volume_equiv R)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  positivity

theorem relative_volume (R : ℕ) {p : ℕ → ℕ} {a : ℝ} (ha : 0<a)
    (up : Tendsto p atTop atTop) (scale : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (vol R n : ℝ)/vol R (p n)) atTop (𝓝 ((1/a)^R)) := by
  have v := normalized_volume R
  have h := (v.div (v.comp up) one_ne_zero).div (scale.pow R) (pow_ne_zero R ha.ne')
  simp only [div_one,one_div,inv_pow] at h ⊢
  apply h.congr'
  filter_upwards [up.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hn hm
  have ppos : (p n : ℝ) ≠ 0 := by positivity
  have npos : (n:ℝ) ≠ 0 := by positivity
  have good : (vol R (p n) : ℝ) ≠ 0 := by exact_mod_cast (vol_pos R _).ne'
  have fac : (R.factorial:ℝ) ≠ 0 := by positivity
  dsimp
  rw [div_pow]
  field_simp

theorem ball_fraction_zero (R : ℕ) :
    Tendsto (fun n : ℕ => (vol R n:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
  have h := (normalized_volume R).mul
    ((tendsto_pow_const_div_const_pow_of_one_lt R (by norm_num : (1:ℝ)<2)).div_const (R.factorial:ℝ))
  simp only [zero_div,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have npos : (n:ℝ) ≠ 0 := by positivity
  have fac : (R.factorial:ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def short (y : ℝ) (n : ℕ) := ⌊(n:ℝ)/y⌋₊
noncomputable def long (y : ℝ) (n : ℕ) := n-short y n

theorem short_le {y : ℝ} (hy : 1≤y) (n : ℕ) : short y n ≤ n := by
  apply Nat.floor_le_of_le
  exact div_le_self (Nat.cast_nonneg _) hy

theorem short_scale {y : ℝ} (hy : 1<y) :
    Tendsto (fun n : ℕ => (short y n:ℝ)/n) atTop (𝓝 (1/y)) := by
  have pos : 0<y := zero_lt_one.trans hy
  have grow : Tendsto (fun n : ℕ => (n:ℝ)/y) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const pos
  have h := (tendsto_nat_floor_div_atTop.comp grow).mul_const (1/y)
  rw [one_mul] at h
  apply h.congr
  intro n
  change (short y n:ℝ)/((n:ℝ)/y)*(1/y) = _
  by_cases hn : (n:ℝ)=0
  · simp [hn]
  · field_simp

theorem long_scale {y : ℝ} (hy : 1<y) :
    Tendsto (fun n : ℕ => (long y n:ℝ)/n) atTop (𝓝 (1-1/y)) := by
  apply (tendsto_const_nhds.sub (short_scale hy)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have nz : (n:ℝ)≠0 := by positivity
  simp only [long,Nat.cast_sub (short_le hy.le n)]
  change 1-(short y n:ℝ)/n = ((n:ℝ)-short y n)/n
  field_simp

theorem grow_of_scale {p : ℕ → ℕ} {a : ℝ} (ha : 0<a)
    (h : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 a)) : Tendsto p atTop atTop := by
  have g := Tendsto.pos_mul_atTop ha h (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply g.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (p n:ℝ)/n*n = _
  exact div_mul_cancel₀ _ (by positivity)

#print axioms relative_volume
#print axioms ball_fraction_zero
#print axioms short_scale
#print axioms long_scale

end Green40CoveringBlockLimits
