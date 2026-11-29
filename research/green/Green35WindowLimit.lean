import Green35WindowHalfLower
import Green35WindowEndpoints

/-! Quantitative completeness of the finite relaxation and comparison of both upstream constants. -/
namespace Green35Window
open Filter
open scoped Topology ENNReal

/-- A convenient explicit factor uniform over all positive grid sizes. -/
noncomputable def errorFactor (n : ℕ) : ℝ := (1 + (Real.sqrt n)⁻¹)^2

/-- A box of integer width `ceil (sqrt n)` attains the relative error factor. -/
theorem exists_width {n : ℕ} (hn : 0 < n) :
    ∃ h : ℕ, 0 < h ∧ loss n h ≤ errorFactor n := by
  let s := Real.sqrt n
  let h := ⌈s⌉₊
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have sp : 0 < s := Real.sqrt_pos.mpr np
  have lo : s ≤ (h:ℝ) := Nat.le_ceil _
  have hi : (h:ℝ) < s+1 := Nat.ceil_lt_add_one sp.le
  have hp : (0:ℝ) < h := sp.trans_le lo
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have invn : s⁻¹*(n:ℝ) = s := by
    calc
      _ = s⁻¹*s^2 := congrArg (fun r : ℝ => s⁻¹*r) (Real.sq_sqrt np.le).symm
      _ = _ := by field_simp
  have left : ((n:ℝ)-1+h)/n ≤ 1+s⁻¹ := by
    rw [div_le_iff₀ np,add_mul,one_mul,invn];linarith
  have right : ((h:ℝ)+1)/h ≤ 1+s⁻¹ := by
    have invle : (h:ℝ)⁻¹ ≤ s⁻¹ := inv_anti₀ sp lo
    calc
      _ = 1+(h:ℝ)⁻¹ := by field_simp
      _ ≤ _ := by linarith
  refine ⟨h,by exact_mod_cast hp,?_⟩
  calc
    loss n h = (((n:ℝ)-1+h)/n)*(((h:ℝ)+1)/h) := by unfold loss;ring
    _ ≤ (1+s⁻¹)*(1+s⁻¹) := mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by dsimp [errorFactor,s];ring

/-- Explicit bounds for both endpoints at each grid size. The published
half-length relaxation is twice `value n`. -/
theorem bracket {n : ℕ} (hn : 0 < n) :
    (value n ≤ (Green35.c ⊤).toReal ∧ (Green35.c ⊤).toReal ≤ errorFactor n * value n) ∧
    (2*value n ≤ Constant1a.C1a ∧ Constant1a.C1a ≤ 2*(errorFactor n * value n)) := by
  obtain ⟨h,hh,loss_le⟩ := exists_width hn
  have finite : Green35.c ⊤ ≠ ⊤ := by
    obtain ⟨M,_,p,hp,cap⟩ := feasible_nonempty hn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (green_le_window hn hh hp cap)
  have upper := mul_le_mul_of_nonneg_right loss_le (value_nonneg hn)
  refine ⟨⟨(ENNReal.ofReal_le_iff_le_toReal finite).mp (value_le_green hn),
    (green_le_value hn hh).trans upper⟩,value_le_half hn,?_⟩
  have b := half_le_value hn hh
  linarith only [b,upper]

private theorem factor_tendsto : Tendsto errorFactor atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  change Tendsto (fun n : ℕ => (1 + (Real.sqrt n)⁻¹)^2) atTop (𝓝 1)
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add inv).pow 2

/-- All positive integer resolutions converge to Green's exact continuous infimum. -/
theorem tendsto_value : Tendsto value atTop (𝓝 (Green35.c ⊤).toReal) := by
  let c := (Green35.c ⊤).toReal
  have lower : Tendsto (fun n => c/errorFactor n) atTop (𝓝 c) := by
    change Tendsto ((fun _ : ℕ => c) / errorFactor) atTop (𝓝 c)
    simpa only [div_one] using (tendsto_const_nhds (x:=c)).div factor_tendsto (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : 0 < errorFactor n := by dsimp [errorFactor];positivity
    apply (div_le_iff₀ pos).mpr
    simpa only [mul_comm (value n)] using (bracket hn).1.2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bracket hn).1.1

/-- The finite window values in the normalization of Cloninger–Steinerberger
and Tomar converge to Tao's actual pointwise optimization constant. -/
theorem tendsto_half_value : Tendsto (fun n => 2*value n) atTop (𝓝 Constant1a.C1a) := by
  have lower : Tendsto (fun n => Constant1a.C1a/errorFactor n) atTop (𝓝 Constant1a.C1a) := by
    change Tendsto ((fun _ : ℕ => Constant1a.C1a) / errorFactor) atTop (𝓝 Constant1a.C1a)
    simpa only [div_one] using (tendsto_const_nhds (x:=Constant1a.C1a)).div factor_tendsto (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : 0 < errorFactor n := by dsimp [errorFactor];positivity
    apply (div_le_iff₀ pos).mpr
    simpa only [mul_assoc,mul_comm (value n)] using (bracket hn).2.2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (bracket hn).2.1

/-- This identity includes the distinct support, test-function and supremum
conventions in the two pinned upstream definitions. -/
theorem normalization : Constant1a.C1a = 2*(Green35.c ⊤).toReal :=
  tendsto_nhds_unique tendsto_half_value (tendsto_const_nhds.mul tendsto_value)

/-- The identity in Green's extended-nonnegative-real codomain. -/
theorem green_eq_half : Green35.c ⊤ = ENNReal.ofReal (Constant1a.C1a/2) := by
  obtain ⟨M,_,p,hp,cap⟩ := feasible_nonempty (by decide : 0 < 1)
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (green_le_window (by decide : 0 < 1) (by decide : 0 < 1) hp cap)
  rw [normalization,show 2*(Green35.c ⊤).toReal/2=(Green35.c ⊤).toReal by ring,
    ENNReal.ofReal_toReal finite]

#print axioms green_eq_half

#print axioms errorFactor
#print axioms exists_width
#print axioms bracket
#print axioms tendsto_value
#print axioms tendsto_half_value
#print axioms normalization
end Green35Window
