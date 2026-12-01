import HallSquareWindowOriginal

/-! Both signs of every gap level occur along explicit integer families. -/
open Filter
open scoped Topology
namespace Hall.NearSquareGaps

noncomputable def limitValue (r : ℤ) : ℝ := 8*(r : ℝ)^3/scale (6*|r|)

theorem realizes_level (r : ℤ) (hr : r ≠ 0) :
    ∃ a x y : ℕ → ℤ, Tendsto a atTop atTop ∧
      (∀ᶠ n in atTop, 100*|x n-(a n)^2|^3 ≤ (a n)^2) ∧
      (∀ᶠ n in atTop, (y n)^2 ≠ (x n)^3) ∧
      Tendsto (fun n => (((y n)^2-(x n)^3 : ℤ) : ℝ)/(|x n| : ℝ)^(3/4 : ℝ))
        atTop (𝓝 (limitValue r)) := by
  let k := |r|
  let a (n : ℕ) : ℤ := 6*k*(n : ℤ)^2
  let u (n : ℕ) : ℤ := 2*r*n
  let x (n : ℕ) := (a n)^2+2*u n
  let y (n : ℕ) := (a n)^3+3*a n*u n+k
  have kp : 0 < k := abs_pos.mpr hr
  have kin : 1 ≤ k := by omega
  have kinR : 0 < (k : ℝ) := by exact_mod_cast kp
  have cast_lim : Tendsto (fun n : ℕ => (n : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a_lim : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono' _ _ cast_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have big : (1 : ℤ) ≤ n := by exact_mod_cast hn
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ 6*k-1 by omega) (sq_nonneg (n : ℤ)),
      mul_nonneg (show 0 ≤ (n : ℤ) by positivity) (sub_nonneg.mpr big)]
  have rel (n : ℕ) : 2*a n*k=3*(u n)^2 := by
    dsimp [a,u,k]
    nlinarith only [congrArg (fun z : ℤ => 12*(n : ℤ)^2*z) (sq_abs r)]
  have gap (n : ℕ) : (y n)^2-(x n)^3=8*r^3*(n : ℤ)^3+k^2 := by
    change (a n^3+3*a n*u n+k)^2-(a n^2+2*u n)^3=_
    rw [gap_of_parameter _ _ _ (rel n)]
    dsimp [u]
    ring
  have win : ∀ᶠ n in atTop, 100*|x n-a n^2|^3 ≤ a n^2 := by
    filter_upwards [cast_lim.eventually_ge_atTop (200*k)] with n hn
    change 100*|(a n)^2+2*u n-(a n)^2|^3 ≤ a n^2
    rw [add_sub_cancel_left]
    dsimp [u,a]
    simp only [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2),abs_of_nonneg (Int.natCast_nonneg n)]
    change 100*(2*(2*k*(n : ℤ)))^3 ≤ (6*k*n^2)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ k^2*(n : ℤ)^3 by positivity),
      mul_nonneg (show 0 ≤ k^3 by positivity) (show 0 ≤ (n : ℤ)^3 by positivity)]
  have ne : ∀ᶠ n in atTop, y n^2 ≠ x n^3 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply sub_ne_zero.mp
    rw [gap]
    intro hz
    have eq : 8*r^3*(n : ℤ)^3 = -k^2 := by linarith
    have absEq := congrArg abs eq
    simp only [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 8),abs_pow,abs_neg,abs_of_nonneg (Int.natCast_nonneg n),
      abs_of_nonneg kp.le] at absEq
    change 8*k^3*(n : ℤ)^3=k^2 at absEq
    have big : (1 : ℤ) ≤ (n : ℤ)^3 := one_le_pow₀ (by exact_mod_cast hn)
    nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ k^3 by positivity),
      mul_nonneg (sub_nonneg.mpr kin) (sq_nonneg k),sq_pos_of_pos kp]
  refine ⟨a,x,y,a_lim,win,ne,(normalize_iff a x _ _ a_lim win).mpr ?_⟩
  have grow : Tendsto (fun n : ℕ => (n : ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have err := tendsto_bdd_div_atTop_nhds_zero (f := fun _ : ℕ => (k : ℝ)^2)
    (b := (k : ℝ)^2) (B := (k : ℝ)^2) (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl) grow
  have lim := ((tendsto_const_nhds (x := 8*(r : ℝ)^3)).add err).div_const (scale (6*k))
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [gap]
  push_cast
  have factor : scale (a n)=scale (6*k)*(n : ℝ)^3 := by
    unfold scale a
    push_cast
    rw [mul_pow,show ((n : ℝ)^2)^3=((n : ℝ)^3)^2 by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [factor]
  have den : scale (6*k) ≠ 0 := by
    unfold scale
    apply (Real.sqrt_pos_of_pos _).ne'
    exact_mod_cast (show 0 < (6*k)^3 by positivity)
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [den,nn]

#print axioms Hall.NearSquareGaps.realizes_level
end Hall.NearSquareGaps
