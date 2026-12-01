import Green84UnitCharacters

/-! The sum of the first consecutive odd sine modes has a constant sign on each
open half-period, giving its exact integral of absolute value. -/

open Finset Real MeasureTheory

namespace Green84OddSineWindow

noncomputable def trig (m : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range m, Real.sin ((2*j+1:ℕ)*u)

theorem telescope (m : ℕ) (u : ℝ) :
    2*Real.sin u*trig m u=1-Real.cos ((2*m:ℕ)*u) := by
  induction m with
  | zero => simp [trig]
  | succ m ih =>
    have plus := Real.cos_add (((2*m+1:ℕ):ℝ)*u) u
    have minus := Real.cos_sub (((2*m+1:ℕ):ℝ)*u) u
    have h₁ : ((2*m+1:ℕ):ℝ)*u+u=((2*(m+1):ℕ):ℝ)*u := by push_cast; ring
    have h₂ : ((2*m+1:ℕ):ℝ)*u-u=((2*m:ℕ):ℝ)*u := by push_cast; ring
    rw [h₁] at plus
    rw [h₂] at minus
    rw [trig,sum_range_succ,← trig,mul_add,ih]
    linarith

theorem nonneg (m : ℕ) {u : ℝ} (hu : 0≤u) (hv : u≤Real.pi) : 0 ≤ trig m u := by
  rcases hu.eq_or_lt with rfl|h
  · simp [trig]
  rcases hv.eq_or_lt with rfl|h'
  · unfold trig
    simp only [Real.sin_nat_mul_pi, sum_const_zero, le_refl]
  have hpos := Real.sin_pos_of_pos_of_lt_pi h h'
  have pos := Real.cos_le_one (((2*m:ℕ):ℝ)*u)
  by_contra! hn
  nlinarith [telescope m u,mul_neg_of_pos_of_neg hpos hn]

theorem trig_cont (m : ℕ) : Continuous (trig m) := by unfold trig; fun_prop

theorem half_neg (m : ℕ) (x : ℝ) : trig m (2*Real.pi*(x+1/2))= -trig m (2*Real.pi*x) := by
  unfold trig
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have h : Odd (2*j+1) := ⟨j,rfl⟩
  rw [show ((2*j+1:ℕ):ℝ)*(2*Real.pi*(x+1/2))=
    ((2*j+1:ℕ):ℝ)*(2*Real.pi*x)+((2*j+1:ℕ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_add,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi,h.neg_one_pow]
  ring

theorem half_integral (j : ℕ) :
    (∫ x in (0:ℝ)..(1/2:ℝ),Real.sin (((2*j+1:ℕ):ℝ)*(2*Real.pi*x))) =
      1/(Real.pi*(2*j+1)) := by
  let a : ℝ := ((2*j+1:ℕ):ℝ)*(2*Real.pi)
  have ha : a≠0 := by dsimp [a]; positivity
  have sub := intervalIntegral.integral_comp_mul_left Real.sin (a:=0) (b:=(1/2:ℝ)) ha
  have h : Odd (2*j+1) := ⟨j,rfl⟩
  rw [show (fun x : ℝ => Real.sin (((2*j+1:ℕ):ℝ)*(2*Real.pi*x))) = fun x => Real.sin (a*x)
      by funext x; dsimp [a]; ring_nf,sub,mul_zero,integral_sin]
  have one : a*(1/2)=((2*j+1:ℕ):ℝ)*Real.pi := by dsimp [a]; ring
  rw [one,Real.cos_zero,Real.cos_nat_mul_pi,h.neg_one_pow]
  dsimp [a]
  push_cast
  field_simp
  ring

theorem absolute_mean (m : ℕ) :
    (∫ x in (0:ℝ)..1,|trig m (2*Real.pi*x)|) =
      (2/Real.pi)*∑ j ∈ range m, 1/(2*(j:ℝ)+1) := by
  let F (x : ℝ) := |trig m (2*Real.pi*x)|
  have cf : Continuous F := ((trig_cont m).comp (continuous_const.mul continuous_id)).abs
  have eq : (∫ x in (0:ℝ)..1,F x)=2*(∫ x in (0:ℝ)..1/2,F x) := by
    have h := intervalIntegral.integral_comp_add_right F (a:=0) (b:=(1/2:ℝ)) (1/2)
    have v (x : ℝ) : F (x+1/2)=F x := by simp only [F,half_neg,abs_neg]
    simp_rw [v] at h
    norm_num at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(1/2:ℝ)) (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    linarith
  change (∫ x in (0:ℝ)..1,F x)=_
  rw [eq]
  have equal : (∫ x in (0:ℝ)..1/2,F x)=(∫ x in (0:ℝ)..1/2,trig m (2*Real.pi*x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hx
    apply abs_of_nonneg
    exact nonneg m (mul_nonneg (by positivity) hx.1) (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 hx.2)])
  rw [equal]
  unfold trig
  rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [half_integral,mul_sum]
  apply sum_congr rfl
  intro j _
  have h : 2*(j:ℝ)+1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero,h]

end Green84OddSineWindow
