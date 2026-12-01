import Green51ShearInsuranceVolume

/-! # Sublinear deletion budgets have sublinear overhead -/

open scoped Pointwise

open Filter Real Green51ShearErasureCodes Green51ShortErasureBudgets Green51FixedErasureRedundancy
open scoped Topology

namespace Green51ShearLibraryInsurance

theorem sublinear_overhead (s d : ℕ → ℕ) (grow : Tendsto s atTop atTop)
    (sub : Tendsto (fun i => (d i:ℝ)/s i) atTop (𝓝 0)) :
    Tendsto (fun i => (overhead (s i) (d i+1):ℝ)/s i) atTop (𝓝 0) := by
  let n := fun i => 2*s i
  have gn : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => (show s i ≤ n i by dsimp [n];omega)) grow
  have gs : Tendsto (fun i => (s i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have ratio : Tendsto (fun i => ((d i+1:ℕ):ℝ)/s i) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,zero_add,Pi.inv_apply] using sub.add gs.inv_tendsto_atTop
  have half : ∀ᶠ i in atTop,0 < d i+1 ∧ d i+1 < n i ∧ d i+1 ≤ n i/2 := by
    filter_upwards [ratio.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),gs.eventually_gt_atTop 0] with i h pos
    have lt : d i+1 < s i := by exact_mod_cast (show ((d i+1:ℕ):ℝ) < s i by simpa using (div_lt_iff₀ pos).mp h)
    dsimp [n]
    omega
  have norm : Tendsto (fun i => ((d i+1:ℕ):ℝ)/n i) atTop (𝓝 0) := by
    convert ratio.div_const 2 using 1
    · ext i
      simp only [n,Nat.cast_mul,Nat.cast_ofNat]
      ring
    · norm_num
  have mass := entropy_rate n (fun i => d i+1) gn half norm
  rw [binEntropy_zero] at mass
  have bound : Tendsto (fun i => (logb 2 (volume (n i) (d i+1))+1)/s i) atTop (𝓝 0) := by
    have raw := ((mass.const_mul 2).div_const (log 2)).add gs.inv_tendsto_atTop
    convert raw using 1
    · ext i
      simp only [n,Nat.cast_mul,Nat.cast_ofNat,logb,Pi.inv_apply]
      ring
    · simp
  apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ bound
  filter_upwards with i
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [overhead,Nat.cast_add,Nat.cast_one,n]
  have z := Real.natLog_le_logb (volume (2*s i) (d i+1)) 2
  norm_num only [Nat.cast_ofNat] at z
  linarith

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.sublinear_overhead
