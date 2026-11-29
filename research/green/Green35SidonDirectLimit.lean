import Green35SidonRoundingLimits

/-! Unconditional convergence for all above-logarithmic, sublinear multiplicities. -/
namespace Green35SidonRounding
open Filter Green35Polynomial Green35Sidon
open scoped Topology ENNReal

/-- The exact Cilleruelo–Ruzsa–Vinuesa constant occurs along every sequence with
`log N = o(g)` and `g = o(N)`, with no fixed-cap limit hypothesis. -/
theorem direct_sparse_limit {g N : ℕ → ℕ} (hg : Tendsto g atTop atTop) (hN : Tendsto N atTop atTop)
    (sparse : Tendsto (fun j => (g j:ℝ)/(N j:ℝ)) atTop (𝓝 0))
    (logs : Tendsto (fun j => Real.log (N j:ℝ)/(g j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (extremal (g j) (N j):ℝ)/Real.sqrt ((g j:ℝ)*N j))
      atTop (𝓝 sigma) := by
  obtain ⟨conditions,factors⟩ := finite_rate_along hg hN sparse logs
  have low : Tendsto (fun j => factor (g j) (N j)*sigma) atTop (𝓝 sigma) := by
    simpa only [one_mul] using factors.mul_const sigma
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [conditions] with j h
    exact interval_rate h.1 h.2.1 h.2.2
  · have bp : 0≤B := inv_nonneg.mpr green_positive.le
    filter_upwards [tendsto_atTop.mp hg 1,tendsto_atTop.mp hN 1] with j gj nj
    have rp : 0<Real.sqrt ((g j:ℝ)*N j) := by positivity
    rw [sigma_eq,div_le_iff₀ rp,←Real.sqrt_mul bp]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by simpa only [mul_assoc] using extremal_green_upper (g j) (N j))

/-- The normalized maximum under the literal Erdős 158 unordered predicate has
limit `sqrt 2 * sigma` throughout the same range. -/
theorem direct_b2_limit {g N : ℕ → ℕ} (hg : Tendsto g atTop atTop) (hN : Tendsto N atTop atTop)
    (sparse : Tendsto (fun j => (g j:ℝ)/(N j:ℝ)) atTop (𝓝 0))
    (logs : Tendsto (fun j => Real.log (N j:ℝ)/(g j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (extremal (2*g j) (N j):ℝ)/Real.sqrt ((g j:ℝ)*N j))
      atTop (𝓝 (Real.sqrt 2*sigma)) := by
  have grows : Tendsto (fun j => 2*g j) atTop atTop := tendsto_atTop.mpr fun k =>
    (tendsto_atTop.mp hg k).mono fun j h => by omega
  have sp : Tendsto (fun j => ((2*g j:ℕ):ℝ)/(N j:ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using sparse.const_mul 2
  have lg : Tendsto (fun j => Real.log (N j:ℝ)/((2*g j:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_two,div_mul_eq_div_div_swap,zero_div] using logs.div_const 2
  have cv := (direct_sparse_limit grows hN sp lg).const_mul (Real.sqrt 2)
  convert cv using 1
  ext j
  push_cast
  rw [mul_assoc (2:ℝ),Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  have ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ ne]

#print axioms direct_sparse_limit
#print axioms direct_b2_limit
end Green35SidonRounding
