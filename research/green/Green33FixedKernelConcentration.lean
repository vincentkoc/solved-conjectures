import Green33FixedKernelMean
open Finset Filter Green33SlideFloor Green33SlideConcentration Green33LayerSlides
open scoped Pointwise Topology
namespace Green33KernelLaw
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

omit [DecidableEq H] in
theorem kernel_load (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) :
    squareLoad π T ≤ T.card * (Fintype.card π.ker : ℝ) := by
  have s : ∑ c : ZMod m, (layer π T c).card = T.card := by
    simpa [layer] using sum_card_fiberwise_eq_card_filter T (univ : Finset (ZMod m)) π
  have r : ∑ c : ZMod m, ((layer π T c).card : ℝ) = T.card := by exact_mod_cast s
  rw [← r,sum_mul]
  apply sum_le_sum
  intro c _
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast fiber_capacity π onto T c

theorem tail_recenter (π : H →+ ZMod m) (T : Finset H) (μ x ε : ℝ) (near : |μ-x| ≤ ε/2) :
    slideTail π T x ε ≤ slideTail π T μ (ε/2) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card _)
  intro h hh
  have bad := (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have t := abs_sub_le (coverage π T h) μ x
  linarith

theorem fixed_kernel_typical {ι : Type*} {l : Filter ι} (n m : ι → ℕ+) (T : ∀ i, Finset (ZMod (n i)))
    (π : ∀ i, ZMod (n i) →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i)) (K : ℕ)
    (degree : ∀ i, Fintype.card (π i).ker = K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i => slideTail (π i) (T i) (1-(1-1/(K : ℝ))^K) ε) l (𝓝 0) := by
  intro ε ep
  let x : ℝ := 1-(1-1/(K : ℝ))^K
  let μ (i : ι) := meanCoverage (π i) (T i)
  have mean := fixed_kernel_mean n m T π onto K degree grow crit dense
  have near : ∀ᶠ i in l, |μ i-x| ≤ ε/2 :=
    (Metric.tendsto_nhds.mp mean _ (half_pos ep)).mono (fun i h => by rw [Real.dist_eq] at h; exact h.le)
  obtain ⟨lin,quad⟩ := Green33TailEnergy.card_limits n (fun i => (T i).card) grow crit
  have cap := (((quad.mul (lin.mul_const (K : ℝ))).div_const 4).div_const ((ε/2)^2))
  simp only [zero_mul,mul_zero,zero_div] at cap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0 : ℝ)) tendsto_const_nhds cap
  · exact Filter.Eventually.of_forall fun i => by unfold slideTail; positivity
  · filter_upwards [near] with i hi
    apply (tail_recenter _ _ _ _ _ hi).trans
    apply (le_div_iff₀ (sq_pos_of_pos (half_pos ep))).mpr
    apply (tail_variance _ _ _ (half_pos ep).le).trans
    apply (slide_variance_bound (π i) (T i)).trans
    have load := kernel_load (π i) (onto i) (T i)
    rw [degree i] at load
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right load (Nat.cast_nonneg _)
#print axioms fixed_kernel_typical
end Green33KernelLaw
