import Green51SublinearShearInsurance

/-! # Asymptotically unit rate is equivalent to a sublinear erasure budget -/

open scoped Pointwise

open Filter Green51ShearErasureCodes Green51ShortErasureBudgets Green51FixedErasureRedundancy
open scoped Topology

namespace Green51ShearLibraryInsurance

theorem width_rate_iff (s d : ℕ → ℕ) (grow : Tendsto s atTop atTop) :
    Tendsto (fun i => (width (s i) (d i):ℝ)/s i) atTop (𝓝 1) ↔
      Tendsto (fun i => (d i:ℝ)/s i) atTop (𝓝 0) := by
  have gs : Tendsto (fun i => (s i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have size : ∀ᶠ i in atTop,(s i:ℝ)+(d i:ℝ) ≤ width (s i) (d i) := by
    filter_upwards [grow.eventually_gt_atTop 0] with i hi
    exact_mod_cast singleton_bound hi (width_feasible (s i) (d i))
  constructor
  · intro rate
    apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (by positivity) (by positivity)) _
      (show Tendsto (fun i => (width (s i) (d i):ℝ)/s i-1) atTop (𝓝 0) by simpa using rate.sub_const 1)
    filter_upwards [size,gs.eventually_gt_atTop 0] with i h hi
    have bound := (div_le_div_iff_of_pos_right hi).mpr h
    rw [add_div,div_self hi.ne'] at bound
    linarith
  · intro sub
    have h := sublinear_overhead s d grow sub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (1:ℝ))
      (h:=fun i => 1+(overhead (s i) (d i+1):ℝ)/s i)
      tendsto_const_nhds (by simpa using h.const_add 1)
    · filter_upwards [size,gs.eventually_gt_atTop 0] with i bound hi
      exact (one_le_div hi).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (d i)])
    · filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),gs.eventually_gt_atTop 0] with i room hi
      have small : overhead (s i) (d i+1) ≤ s i := by
        exact_mod_cast (show (overhead (s i) (d i+1):ℝ) ≤ s i by simpa using ((div_lt_iff₀ hi).mp room).le)
      have hs : 0 < s i := by exact_mod_cast hi
      have up := blind_width_bound hs small
      have mono := width_le (feasible_mono (Nat.le_succ _) (width_feasible (s i) (d i+1)))
      have bound : (width (s i) (d i):ℝ) ≤ s i+(overhead (s i) (d i+1):ℝ) := by exact_mod_cast mono.trans up
      simpa [add_div,hi.ne'] using (div_le_div_of_nonneg_right bound hi.le)

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.width_rate_iff
