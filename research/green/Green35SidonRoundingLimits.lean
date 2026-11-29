import Green35SidonRoundingRate

/-! The relative error in the finite rounding theorem vanishes along every sparse, above-logarithmic path. -/
namespace Green35SidonRounding
open Filter
open scoped Topology

/-- The finite rate is eventually applicable, and its relative factor tends to one. -/
theorem finite_rate_along {g N : ℕ → ℕ} (hg : Tendsto g atTop atTop) (hN : Tendsto N atTop atTop)
    (sparse : Tendsto (fun j => (g j:ℝ)/(N j:ℝ)) atTop (𝓝 0))
    (logs : Tendsto (fun j => Real.log (N j:ℝ)/(g j:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ j : ℕ in atTop, 0<g j ∧ 3*g j≤N j+1 ∧
      16*Real.log (2*(N j:ℝ)+2) ≤ g j) ∧
      Tendsto (fun j => factor (g j) (N j)) atTop (𝓝 1) := by
  have gr : Tendsto (fun j => (g j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg
  have nr : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have scaled : Tendsto (fun j => Real.log (2*(N j:ℝ)+2)/(g j:ℝ)) atTop (𝓝 0) := by
    have upper := ((tendsto_inv_atTop_zero.comp gr).const_mul (Real.log 4)).add logs
    simp only [mul_zero,zero_add] at upper
    apply squeeze_zero' (Eventually.of_forall fun j => div_nonneg (Real.log_nonneg
      (by have := Nat.cast_nonneg (α:=ℝ) (N j);linarith)) (Nat.cast_nonneg _)) _ upper
    filter_upwards [tendsto_atTop.mp hN 1] with j hj
    have np : (0:ℝ)<N j := by exact_mod_cast hj
    have n1 : (1:ℝ)≤N j := by exact_mod_cast hj
    have le : Real.log (2*(N j:ℝ)+2) ≤ Real.log (4*(N j:ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) np.ne'] at le
    simpa only [div_eq_mul_inv,add_mul,Function.comp_apply] using
      div_le_div_of_nonneg_right le (Nat.cast_nonneg (g j))
  have conditions : ∀ᶠ j : ℕ in atTop, 0<g j ∧ 3*g j≤N j+1 ∧
      16*Real.log (2*(N j:ℝ)+2) ≤ g j := by
    filter_upwards [(tendsto_order.mp sparse).2 (1/3) (by norm_num),
      (tendsto_order.mp scaled).2 (1/16) (by norm_num),tendsto_atTop.mp hg 1,
      tendsto_atTop.mp hN 1] with j s d gj nj
    have gp : (0:ℝ)<g j := by exact_mod_cast gj
    have np : (0:ℝ)<N j := by exact_mod_cast nj
    have room := (div_lt_iff₀ np).mp s
    have enough := (div_lt_iff₀ gp).mp d
    have eq : 3*g j≤N j := by exact_mod_cast (show 3*(g j:ℝ)≤N j by linarith)
    exact ⟨gj,by omega,by linarith⟩
  refine ⟨conditions,?_⟩
  have δ : Tendsto (fun j => slack (g j) (N j)) atTop (𝓝 0) := by
    simpa [slack,mul_div_assoc] using (scaled.const_mul 4).sqrt
  have cells : Tendsto (fun j => ((N j+1-2*g j:ℕ):ℝ)/(N j:ℝ)) atTop (𝓝 1) := by
    have cv := ((tendsto_const_nhds (x:=(1:ℝ))).sub (sparse.const_mul 2)).add (tendsto_inv_atTop_zero.comp nr)
    simp only [mul_zero,sub_zero,add_zero] at cv
    apply cv.congr'
    filter_upwards [conditions,tendsto_atTop.mp hN 1] with j r hj
    have np : (N j:ℝ)≠0 := by positivity
    have room := r.2.1
    simp only [Function.comp_apply]
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]
    field_simp
    ring
  have widths : Tendsto (fun j => (2*(g j:ℝ))/(2*g j+1)) atTop (𝓝 1) := by
    have grow := gr.const_mul_atTop (by norm_num : (0:ℝ)<2)
    have large : Tendsto (fun j => 2*(g j:ℝ)+1) atTop atTop := by
      apply tendsto_atTop_mono (fun j => (by linarith : 2*(g j:ℝ) ≤ 2*g j+1)) grow
    have d := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp large)
    simp only [sub_zero] at d
    apply d.congr';apply Eventually.of_forall;intro j
    have p : (2*(g j:ℝ)+1)≠0 := by positivity
    simp only [Function.comp_apply]
    field_simp
    ring
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub (δ.const_mul 2)
  have b := (tendsto_const_nhds (x:=(1:ℝ))).sub δ
  simpa [factor] using ((a.mul b).mul (cells.mul widths).sqrt)

#print axioms finite_rate_along
end Green35SidonRounding
