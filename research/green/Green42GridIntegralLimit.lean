import Green42DiagonalAverages

/-! Convergence of the finite Toeplitz row mass to the half-line integral. -/

open Finset Filter MeasureTheory Set
open scoped Topology Interval
open Green42DiagonalAverages

namespace Green42GridIntegralLimit

noncomputable def point (N i : ℕ) : ℝ := 2*i/N

noncomputable def rectangleSum (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (2/(N:ℝ))*f (point N i)

theorem error_bound (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) (hN : 0<N) (e : ℝ)
    (modulus : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2,
      dist x y ≤ 2/N → dist (f x) (f y) ≤ e) :
    |rectangleSum f N-(∫ x in (0:ℝ)..2, f x)| ≤ 2*e := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have a0 : point N 0=0 := by simp [point]
  have az : point N N=2 := by dsimp [point]; field_simp
  have step (i : ℕ) : point N (i+1)-point N i=2/(N:ℝ) := by simp [point,Nat.cast_add]; ring
  have le (i : ℕ) : point N i ≤ point N (i+1) := by
    have pos : 0 ≤ 2/(N:ℝ) := by positivity
    linarith [step i]
  have sub (i : ℕ) (hi : i ≤ N) : point N i ∈ Icc (0:ℝ) 2 := by
    have h : (i:ℝ) ≤ N := by exact_mod_cast hi
    exact ⟨by dsimp [point]; positivity, (div_le_iff₀ hn).2 (by linarith)⟩
  have cell (i : ℕ) (hi : i<N) :
      |(2/(N:ℝ))*f (point N i)-(∫ x in point N i..point N (i+1),f x)| ≤ e*(2/N) := by
    have small := intervalIntegral.norm_integral_le_of_norm_le_const (a:=point N i) (b:=point N (i+1))
      (f:=fun x => f (point N i)-f x) (C:=e) (by
        intro x hx
        rw [uIoc_of_le (le i)] at hx
        have xy := modulus _ (sub i hi.le) x ⟨(sub i hi.le).1.trans hx.1.le,
          hx.2.trans (sub (i+1) hi).2⟩ (by
          rw [Real.dist_eq,abs_of_nonpos (by linarith [hx.1])]
          linarith [step i,hx.2])
        simpa [Real.dist_eq] using xy)
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hf.intervalIntegrable ..),
      intervalIntegral.integral_const,step,abs_of_nonneg (by positivity)] at small
    exact small
  have tel := intervalIntegral.sum_integral_adjacent_intervals (a:=point N) (n:=N)
    (μ:=volume) (f:=f) (fun i _ => hf.intervalIntegrable ..)
  rw [a0,az] at tel
  rw [← tel,rectangleSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => cell i (mem_range.mp hi)).trans_eq ?_)
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem rectangle_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (rectangleSum f) atTop (𝓝 (∫ x in (0:ℝ)..2,f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,hdist⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε/4) (by positivity)
  have hmesh : Tendsto (fun N : ℕ => 2/(N:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0))).const_mul 2
  filter_upwards [eventually_gt_atTop 0,hmesh.eventually_le_const hd] with N hN hh
  rw [Real.dist_eq]
  have h := error_bound f hf N hN (ε/4) (fun x hx y hy xy => hdist x hx y hy (xy.trans hh))
  linarith

theorem row_eq (f : ℝ → ℝ) (N : ℕ) (hN : 0<N) :
    row (fun j => f (point N j)) N/N = rectangleSum f N-f 0/N := by
  have e : N-1+1=N := by omega
  have s : (∑ j ∈ range N, f (point N j))=(∑ j ∈ range (N-1),f (point N (j+1)))+f 0 := by
    conv_lhs => rw [← e,sum_range_succ']
    simp [e,point]
  rw [rectangleSum,← mul_sum,s,row]
  simp [point]
  ring

theorem row_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => row (fun j => f (point N j)) N/N) atTop (𝓝 (∫ x in (0:ℝ)..2,f x)) := by
  have zero : Tendsto (fun N : ℕ => f 0/N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0))).const_mul (f 0)
  have h := (rectangle_limit f hf).sub zero
  rw [sub_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun N hN => (row_eq f N hN).symm)

end Green42GridIntegralLimit
