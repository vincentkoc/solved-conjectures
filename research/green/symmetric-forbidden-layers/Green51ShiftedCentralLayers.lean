import Green51CosetThreshold

/-! # The Wallis limit at any fixed offset from the central binomial layer -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Filter Real Green51Hyperplane
open scoped Topology

noncomputable def scaledLayer (h m : ℕ) : ℝ :=
  sqrt (2*(m:ℝ)) * ((2*m).choose (m-h):ℝ) / 2^(2*m)

theorem wallis_scaled : Tendsto (fun m : ℕ => sqrt (2*(m:ℝ))*halfLayer m) atTop
    (𝓝 (1/sqrt (2*π))) := by
  have limit := (tendsto_natCast_div_add_atTop (1/2:ℝ)).div
    ((tendsto_const_nhds (x:=(4:ℝ))).mul Wallis.tendsto_W_nhds_pi_div_two) (by positivity)
  have target : sqrt (1/(4*(π/2))) = 1/sqrt (2*π) := by
    rw [show 4*(π/2)=2*π by ring,Real.sqrt_div (by positivity),Real.sqrt_one]
  rw [← target]
  apply limit.sqrt.congr'
  filter_upwards with m
  have pos := halfLayer_pos m
  have id := wallis_identity m
  have wp := Wallis.W_pos m
  have mp : 0 < (m:ℝ)+1/2 := by positivity
  have sqr : (m:ℝ)/((m:ℝ)+1/2)/(4*Wallis.W m) =
      (sqrt (2*(m:ℝ))*halfLayer m)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith only [congrArg ((m:ℝ)*·) id]
  change sqrt ((m:ℝ)/((m:ℝ)+1/2)/(4*Wallis.W m)) = _
  rw [sqr,Real.sqrt_sq (by positivity)]

theorem central_layer : Tendsto (scaledLayer 0) atTop (𝓝 (2/sqrt (2*π))) := by
  convert! (tendsto_const_nhds (x:=(2:ℝ))).mul wallis_scaled using 1
  · ext m
    simp only [scaledLayer,Nat.sub_zero,halfLayer]
    ring
  · ring

theorem offset_ratio (j : ℕ) : Tendsto (fun m : ℕ => ((m:ℝ)-j)/(m+j+1)) atTop (𝓝 1) := by
  simpa only [one_mul,div_one,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using
    tendsto_add_mul_div_add_mul_atTop_nhds (-(j:ℝ)) ((j:ℝ)+1) (1:ℝ) (d:=1) one_ne_zero

theorem offset_scaled (h : ℕ) : Tendsto (scaledLayer h) atTop (𝓝 (2/sqrt (2*π))) := by
  induction h with
  | zero => exact central_layer
  | succ j ih =>
    have h := ih.mul (offset_ratio j)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with m hm
    have same : m-(j+1)+1=m-j := by omega
    have room : 2*m-(m-(j+1)) = m+j+1 := by omega
    have id := Nat.choose_succ_right_eq (2*m) (m-(j+1))
    rw [same,room] at id
    have lift : (((2*m).choose (m-j):ℕ):ℝ)*((m:ℝ)-j) =
        (((2*m).choose (m-(j+1)):ℕ):ℝ)*(m+j+1) := by
      rw [← Nat.cast_sub (by omega : j ≤ m)]
      exact_mod_cast (by simpa using id : (2*m).choose (m-j)*(m-j) =
        (2*m).choose (m-(j+1))*(m+j+1))
    unfold scaledLayer
    have pos : (m:ℝ)+j+1 ≠ 0 := by positivity
    field_simp
    nlinarith only [congrArg (sqrt (2*(m:ℝ))*·) lift]

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.scaledLayer
#print axioms Green51SymmetricLayers.wallis_scaled
#print axioms Green51SymmetricLayers.central_layer
#print axioms Green51SymmetricLayers.offset_ratio
#print axioms Green51SymmetricLayers.offset_scaled
