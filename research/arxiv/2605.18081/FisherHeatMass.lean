import FisherGaussianCoordinate

/-! Positivity and mass preservation for the pinned Euclidean heat flow. -/

open MeasureTheory Real Filter

namespace Arxiv.«2605.18081».GaussianPadding

theorem kernel_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (x y : E d) : 0 < kernel d t x y := by
  unfold kernel; positivity

theorem kernel_bound (d : ℕ) {t : ℝ} (ht : 0 < t) (x y : E d) :
    kernel d t x y ≤ (2*π*t)^(-(d:ℝ)/2) := by
  apply mul_le_of_le_one_right (by positivity)
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private theorem one_formula {t : ℝ} (ht : 0 < t) (x y : E 1) :
    kernel 1 t x y = phi t (oneIso x-oneIso y) := by
  unfold kernel phi
  push_cast
  rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow,
    ← oneIso.norm_map (x-y), map_sub, Real.norm_eq_abs, sq_abs]

theorem kernel_mass (d : ℕ) {t : ℝ} (ht : 0 < t) (y : E d) :
    ∫ x, kernel d t x y = 1 := by
  have one (z : E 1) : ∫ x, kernel 1 t x z = 1 := by
    simp_rw [one_formula ht]
    rw [one_integral (fun x => phi t (x-oneIso z)), integral_sub_right_eq_self, mass_phi ht]
  induction d with
  | zero =>
    have eq (x : E 0) : kernel 0 t x y = 1 := by
      rw [Subsingleton.elim x y]; simp [kernel]
    simp_rw [eq]
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).integral_comp'
      (fun _ => (1:ℝ))]
    simp [MeasureTheory.volume_pi, Measure.real]
  | succ d ih =>
    change (∫ x : E (d+1), kernel (d+1) t x y)=1
    simp_rw [kernel_tensor (d := d) (k := 1) t ht]
    have h := integral_tensor (fun u => kernel d t u (split d 1 y).1)
      (fun w => kernel 1 t w (split d 1 y).2)
    rw [ih,one,mul_one] at h
    exact h

theorem integrable_slice {d : ℕ} {f : E d → ℝ} (cf : Continuous f)
    (pf : ∀ x, 0 < f x) (fi : Integrable f) {t : ℝ} (ht : 0 < t) (x : E d) :
    Integrable (fun y => f y * kernel d t x y) := by
  apply (fi.mul_const ((2*π*t)^(-(d:ℝ)/2))).mono'
  · unfold kernel
    fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pf y) (kernel_pos d ht x y))]
    exact mul_le_mul_of_nonneg_left (kernel_bound d ht x y) (pf y).le

theorem positive_heat {d : ℕ} {f : E d → ℝ} (cf : Continuous f)
    (pf : ∀ x, 0 < f x) (fi : Integrable f) {t : ℝ} (ht : 0 < t) (x : E d) :
    0 < heatFlow f t x := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (f := fun y => f y*kernel d t x y)
  · unfold kernel; fun_prop
  · exact integrable_slice cf pf fi ht x
  · exact fun y => (mul_pos (pf y) (kernel_pos d ht x y)).le
  · exact (mul_pos (pf 0) (kernel_pos d ht x 0)).ne'

theorem heat_mass {d : ℕ} {f : E d → ℝ} (cf : Continuous f)
    (pf : ∀ x, 0 < f x) (mf : ∫ y, f y = 1) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatFlow f t x = 1 := by
  let H (y x : E d) := f y * kernel d t x y
  have hi (y : E d) : Integrable (H y) :=
    (integrable_of_integral_eq_one (kernel_mass d ht y)).const_mul _
  have hm (y : E d) : ∫ x, H y x = f y := by
    simp [H, integral_const_mul, kernel_mass d ht]
  have hn (y x : E d) : ‖H y x‖ = H y x := Real.norm_of_nonneg (mul_pos (pf _) (kernel_pos d ht ..)).le
  have prod : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff ?_).mpr
    · refine ⟨Eventually.of_forall hi, ?_⟩
      simpa only [Function.uncurry_apply_pair, hn, hm] using integrable_of_integral_eq_one mf
    · dsimp [H, Function.uncurry, kernel]
      fun_prop
  change (∫ x, ∫ y, H y x) = 1
  rw [← integral_integral_swap prod]
  simpa only [hm] using mf

#print axioms Arxiv.«2605.18081».GaussianPadding.kernel_mass
#print axioms Arxiv.«2605.18081».GaussianPadding.positive_heat
#print axioms Arxiv.«2605.18081».GaussianPadding.heat_mass

end Arxiv.«2605.18081».GaussianPadding
