import Green35WindowProfile

/-! The finite window bound obtained by integrating a convolution over a strip. -/
namespace Green35Window
open MeasureTheory Finset
open scoped Pointwise Convolution

private theorem selected_ae_le {n : ℕ} (P : Finset (Fin n × Fin n))
    {g : Fin n → ℝ → ℝ} {f : ℝ → ℝ} (hg : ∀ i, Integrable (g i)) (hf : Integrable f)
    (hg0 : ∀ i t, 0 ≤ g i t) (hgf : ∀ t, ∑ i, g i t ≤ f t) :
    ∀ᵐ x, (∑ ij ∈ P, (g ij.1 ⋆ g ij.2) x) ≤ (f ⋆ f) x := by
  let mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have good : ∀ᵐ x, ∀ ij : Fin n × Fin n, ConvolutionExistsAt (g ij.1) (g ij.2) x mul volume :=
    ae_all_iff.mpr fun ij => (hg ij.1).ae_convolution_exists mul (hg ij.2)
  filter_upwards [good,hf.ae_convolution_exists mul hf] with x hp hff
  change (∑ ij ∈ P, ∫ t, g ij.1 t * g ij.2 (x-t)) ≤ ∫ t, f t * f (x-t)
  have hpint (ij : Fin n × Fin n) : Integrable (fun t => g ij.1 t * g ij.2 (x-t)) := hp ij
  rw [← integral_finsetSum P (fun ij _ => hpint ij)]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun t => sum_nonneg fun ij _ => mul_nonneg (hg0 ..) (hg0 ..)
  · exact hff
  · apply Filter.Eventually.of_forall
    intro t
    calc
      _ ≤ ∑ ij : Fin n × Fin n, g ij.1 t * g ij.2 (x-t) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ij _ _ => mul_nonneg (hg0 ..) (hg0 ..)
      _ = (∑ i, g i t) * ∑ j, g j (x-t) := by rw [Fintype.sum_prod_type,sum_mul_sum]
      _ ≤ _ := mul_le_mul (hgf t) (hgf _) (sum_nonneg fun _ _ => hg0 ..)
        ((sum_nonneg fun _ _ => hg0 ..).trans (hgf t))

/-- A family of bins of width `w` bounded in sum by `f` inherits all the
window bounds from any essential upper bound on `f ⋆ f`. -/
theorem windowMass_le_integral {n : ℕ} {g : Fin n → ℝ → ℝ} {f : ℝ → ℝ}
    (hg : ∀ i, Integrable (g i)) (hf : Integrable f) (hg0 : ∀ i t, 0 ≤ g i t)
    (hgf : ∀ t, ∑ i, g i t ≤ f t) (u : ℝ) {w : ℝ} (hw : 0 < w)
    (hsupp : ∀ i : Fin n, Function.support (g i) ⊆
      Set.Icc (u+i.val*w) (u+(i.val+1)*w)) {M : ℝ}
    (bound : ∀ᵐ x, (f ⋆ f) x ≤ M) (l : ℤ) (h : ℕ) :
    windowMass (fun i => ∫ t, g i t) l h ≤ (h+1:ℝ)*w*M := by
  classical
  let P : Finset (Fin n × Fin n) := univ.filter fun ij =>
    l < (ij.1.val:ℤ)+ij.2.val ∧ (ij.1.val:ℤ)+ij.2.val ≤ l+h
  let A := 2*u+((l:ℝ)+1)*w
  let B := 2*u+((l:ℝ)+h+2)*w
  let S (x : ℝ) := ∑ ij ∈ P, (g ij.1 ⋆ g ij.2) x
  have integral_S : (∫ x, S x) = windowMass (fun i => ∫ t, g i t) l h := by
    dsimp only [S]
    rw [integral_finsetSum]
    · simp_rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hg _) (hg _)]
      simp [P,windowMass,Finset.sum_filter,Fintype.sum_prod_type]
    · exact fun ij _ => (hg ij.1).integrable_convolution _ (hg ij.2)
  have zero (x : ℝ) (hx : x ∉ Set.Icc A B) : S x = 0 := by
    apply sum_eq_zero
    intro ij hij
    have hij' := (mem_filter.mp hij).2
    by_contra nz
    obtain ⟨y,hy,z,hz,ey⟩ := support_convolution_subset_swap
      (ContinuousLinearMap.lsmul ℝ ℝ) (show x ∈ Function.support (g ij.1 ⋆ g ij.2) from nz)
    obtain ⟨hy1,hy2⟩ := hsupp ij.2 hy
    obtain ⟨hz1,hz2⟩ := hsupp ij.1 hz
    have llo : (l:ℝ)+1 ≤ (ij.1.val:ℝ)+ij.2.val := by exact_mod_cast (by omega : l+1 ≤ (ij.1.val:ℤ)+ij.2.val)
    have lhi : (ij.1.val:ℝ)+ij.2.val ≤ (l:ℝ)+h := by exact_mod_cast hij'.2
    apply hx
    dsimp only [A,B]
    rw [← ey]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right llo hw.le,
      mul_le_mul_of_nonneg_right lhi hw.le]
  have nonneg (x : ℝ) : 0 ≤ S x := by
    apply sum_nonneg
    intro ij _
    change 0 ≤ ∫ t, g ij.1 t * g ij.2 (x-t)
    exact integral_nonneg fun t => mul_nonneg (hg0 ..) (hg0 ..)
  have hab : A ≤ B := by dsimp [A,B]; nlinarith [mul_nonneg (Nat.cast_nonneg h : (0:ℝ)≤h) hw.le]
  rw [← integral_S]
  calc
    _ ≤ ∫ x, (Set.Icc A B).indicator (fun _ => M) x := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall nonneg) ?_ ?_
      · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
      · filter_upwards [selected_ae_le P hg hf hg0 hgf,bound] with x hx hb
        by_cases hJ : x ∈ Set.Icc A B
        · rw [Set.indicator_of_mem hJ]; exact hx.trans hb
        · rw [Set.indicator_of_notMem hJ,zero x hJ]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,measureReal_def,
        Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      dsimp [A,B]; ring

#print axioms windowMass_le_integral
end Green35Window
