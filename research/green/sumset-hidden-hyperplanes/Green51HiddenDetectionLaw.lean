import Green51HiddenQueryLimit

/-! # Sampling schedules and the midpoint of the detection transition -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Filter Finset Real Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Topology

theorem floor_schedule (t : ℝ) (ht : 0≤ t) :
    Tendsto (fun n => (⌊t*sqrt (flatTarget 1 n)⌋₊:ℝ)/sqrt (flatTarget 1 n)) atTop (𝓝 t) := by
  let s (n : ℕ) := sqrt (flatTarget 1 n)
  have sp (n) : 0< s n := sqrt_pos.mpr (target_pos (by decide) n)
  have tiny : Tendsto (fun n => 1/s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (target_grows (by decide : 0<1)))
  have lo : Tendsto (fun n => t-1/s n) atTop (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).sub tiny
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · apply Eventually.of_forall
    intro n
    apply (le_div_iff₀ (sp n)).mpr
    have a := Nat.lt_floor_add_one (t*s n)
    have e : (t-1/s n)*s n=t*s n-1 := by field_simp [(sp n).ne']
    rw [e]
    linarith
  · apply Eventually.of_forall
    intro n
    exact (div_le_iff₀ (sp n)).mpr (Nat.floor_le (mul_nonneg ht (sp n).le))

theorem midpoint_queries (p : ℕ → Set.Icc (0:ℝ) 1) {δ : ℝ} (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-((n:ℝ)+2))/sqrt ((n:ℝ)+2)) atTop (𝓝 0)) :
    Tendsto (fun n => farMass n ⌊sqrt ((n:ℝ)+2)⌋₊ (p n) δ/present n 1 (p n)) atTop
      (𝓝 (1-2*normalCDF (-1))) := by
  have mean (n : ℕ) : flatTarget 1 n=(n:ℝ)+2 := by rw [flatTarget,slope_one,one_mul];rfl
  have sched := floor_schedule 1 (by norm_num)
  simp only [one_mul] at sched
  have e := conditional_detection p _ (by norm_num : 0<(1:ℝ)) dp dl (by simpa only [mean] using center)
    sched
  simpa only [mean,sub_zero,neg_zero,normal_midpoint,div_div_eq_mul_div,div_one,mul_comm (normalCDF (-1)) (2:ℝ)] using e

theorem calibrated (x t δ : ℝ) (tp : 0< t) (dp : 0<δ) (dl : δ<1) : ∃ p : ℕ → Set.Icc (0:ℝ) 1,
    (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget 1 n+x*sqrt (flatTarget 1 n)) ∧
    Tendsto (fun n => farMass n ⌊t*sqrt (flatTarget 1 n)⌋₊ (p n) δ/present n 1 (p n)) atTop
      (𝓝 (1-normalCDF (-t-x)/normalCDF (-x))) := by
  obtain ⟨p,hit⟩ := schedule_exists (by decide : 0<1) x
  refine ⟨p,hit,conditional_detection p _ tp dp dl ?_ (floor_schedule t tp.le)⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hit] with n hn
  simp [hn,(sqrt_pos.mpr (target_pos (by decide : 0<1) n)).ne']

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.floor_schedule
#print axioms Green51HiddenFlatSampling.midpoint_queries
#print axioms Green51HiddenFlatSampling.calibrated
