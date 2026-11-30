import Green51UniformSubsetVariance
import Green51PopularLayerSwap

/-! # Concentration of popular layers under uniform sampling without replacement -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

noncomputable def layer_mean (n s h : ℕ) : ℝ :=
  (∑ A∈slice n s,(punctured_layer A h:ℝ))/(slice n s).card

theorem layer_variance {n s : ℕ} (room : s≤Fintype.card (Cube n)) (h : ℕ) :
    slice_variance (n:=n) s (fun A => (punctured_layer A h:ℝ))≤(s:ℝ)*((s-1:ℕ):ℝ)^2 := by
  have bound := subset_variance_bound (univ : Finset (Cube n)) s (fun A => (punctured_layer A h:ℝ))
    (show 0≤((s-1:ℕ):ℝ) by positivity) (by simpa only [card_univ] using room) (swap_popular _ s h)
  exact bound

noncomputable def single_failures (n s h : ℕ) (τ : ℝ) : Finset (Finset (Cube n)) :=
  (slice n s).filter fun A => τ≤|(punctured_layer A h:ℝ)-layer_mean n s h|

theorem single_bound {n s : ℕ} (room : s≤Fintype.card (Cube n)) (h : ℕ) (τ : ℝ) (pos : 0<τ) :
    ((single_failures n s h τ).card:ℝ)/(slice n s).card≤(s:ℝ)*((s-1:ℕ):ℝ)^2/τ^2 := by
  classical
  let B := single_failures n s h τ
  let F (A : Finset (Cube n)) := (punctured_layer A h:ℝ)-layer_mean n s h
  have point (A : Finset (Cube n)) (hA : A∈B) : τ^2≤(F A)^2 := by
    have h₀ : τ≤|F A| := (mem_filter.mp hA).2
    nlinarith only [sq_abs (F A),mul_self_le_mul_self pos.le h₀]
  have sub : B⊆slice n s := filter_subset ..
  have tot : (B.card:ℝ)*τ^2≤∑ A∈slice n s,(F A)^2 := by
    calc _ = ∑ _A∈B,τ^2 := by simp
         _ ≤ ∑ A∈B,(F A)^2 := sum_le_sum point
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have mean := div_le_div_of_nonneg_right tot (show (0:ℝ)≤(slice n s).card by positivity)
  have var := layer_variance room h
  change (∑ A∈slice n s,(F A)^2)/(slice n s).card≤_ at var
  apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
  simpa only [div_mul_eq_mul_div,mul_assoc] using mean.trans var

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.layer_mean
#print axioms Green51UniformSliceConcentration.layer_variance
#print axioms Green51UniformSliceConcentration.single_failures
#print axioms Green51UniformSliceConcentration.single_bound
