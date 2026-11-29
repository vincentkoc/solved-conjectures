import Green35SidonUniformTransfer

/-! The sharp generalized Sidon limits of Cilleruelo–Ruzsa–Vinuesa and their
joint form for every growing sublinear cap. -/
namespace Green35SidonCyclic
open Filter Green35Polynomial Green35Sidon
open scoped Topology

private noncomputable def ratio (g n : ℕ) : ℝ :=
  (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n)

private theorem ratio_upper (g n : ℕ) : ratio g n ≤ sigma := by
  have bp : 0≤B := inv_nonneg.mpr green_positive.le
  by_cases h : 0 < (g:ℝ)*n
  · rw [ratio,sigma_eq,div_le_iff₀ (Real.sqrt_pos.mpr h),←Real.sqrt_mul bp]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by simpa only [mul_assoc] using extremal_green_upper g n)
  · have hz : (g:ℝ)*n=0 := le_antisymm (le_of_not_gt h) (by positivity)
    simp [ratio,hz,sigma_eq]

/-- Both iterated limits of the ordered interval maximum in the published
Theorem 1.4, with the pointwise mass supremum in its equation (1). -/
theorem iterated_limits :
    Tendsto (fun g : ℕ => liminf (fun n : ℕ =>
      (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n)) atTop) atTop (𝓝 sigma) ∧
    Tendsto (fun g : ℕ => limsup (fun n : ℕ =>
      (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n)) atTop) atTop (𝓝 sigma) := by
  have bp : 0<B := inv_pos.mpr green_positive
  have sp : 0<sigma := sigma_eq ▸ Real.sqrt_pos.mpr bp
  have upper (g : ℕ) : atTop.IsBoundedUnder (·≤·) (ratio g) :=
    isBoundedUnder_of ⟨sigma,ratio_upper g⟩
  have lower (g : ℕ) : atTop.IsBoundedUnder (·≥·) (ratio g) :=
    isBoundedUnder_of ⟨0,fun n => by unfold ratio;positivity⟩
  have ord (g : ℕ) := liminf_le_limsup (upper g) (lower g)
  have top (g : ℕ) := limsup_le_of_le (lower g).isCoboundedUnder_le
    (Eventually.of_forall (ratio_upper g))
  have lim : Tendsto (fun g : ℕ => liminf (ratio g) atTop) atTop (𝓝 sigma) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨y,ay,ys⟩ := exists_between (max_lt ha sp)
      have yp : 0<y := (le_max_right ..).trans_lt ay
      have sq : y^2<B := by
        rw [sigma_eq] at ys
        nlinarith only [Real.sq_sqrt bp.le,mul_pos (sub_pos.mpr ys) (add_pos (Real.sqrt_pos.mpr bp) yp)]
      obtain ⟨G,D,good⟩ := (fixedLower_iff_sparseLower B).mp fixed_lower (y^2) (by positivity) sq
      filter_upwards [eventually_ge_atTop (max G 1)] with g hg
      apply ((le_max_left ..).trans_lt ay).trans_le
      apply le_liminf_of_le (upper g).isCoboundedUnder_ge
      filter_upwards [eventually_ge_atTop (max (D*g) 1)] with n hn
      have gp : 0<g := (le_max_right ..).trans hg
      have np : 0<n := (le_max_right ..).trans hn
      have hp : 0<(g:ℝ)*n := by positivity
      rw [ratio,le_div_iff₀ (Real.sqrt_pos.mpr hp)]
      have est := good g n ((le_max_left ..).trans hg) ((le_max_left ..).trans hn)
      have squares : (y*Real.sqrt ((g:ℝ)*n))^2≤(extremal g n:ℝ)^2 := by
        rw [mul_pow,Real.sq_sqrt hp.le,mul_assoc] at *
        exact est
      nlinarith only [squares,Nat.cast_nonneg (α:=ℝ) (extremal g n),
        mul_pos yp (Real.sqrt_pos.mpr hp)]
    · intro b hb
      exact Eventually.of_forall fun g => ((ord g).trans (top g)).trans_lt hb
  exact ⟨lim,tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds ord top⟩

/-- The same ordered limit holds jointly on all growing sublinear cap sequences. -/
theorem ordered_sparse_limit {g n : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (hn : Tendsto (fun j => n j/g j) atTop atTop) :
    Tendsto (fun j => (extremal (g j) (n j):ℝ)/Real.sqrt ((g j:ℝ)*n j))
      atTop (𝓝 sigma) := by
  rw [sigma_eq]
  exact sparse_card_limit fixed_lower hg hn

/-- With the literal unordered Erdős 158 budget the normalized limit acquires
a factor of `sqrt 2`. The finite maxima are identified by `b2_extremal`. -/
theorem unordered_sparse_limit {g n : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (hn : Tendsto (fun j => n j/g j) atTop atTop) :
    Tendsto (fun j => (extremal (2*g j) (n j):ℝ)/Real.sqrt ((g j:ℝ)*n j))
      atTop (𝓝 (Real.sqrt 2*sigma)) := by
  have known : IteratedLower := by simpa only [IteratedLower,←sigma_eq] using iterated_limits.1
  simpa only [Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),←sigma_eq] using sparse_b2_limit known hg hn

#print axioms iterated_limits
#print axioms ordered_sparse_limit
#print axioms unordered_sparse_limit
end Green35SidonCyclic
