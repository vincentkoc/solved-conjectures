import Erdos478MaskObservationSchedules
import Erdos478UniformImageReadouts

/-! Uniformly query any finite family of labelled subpopulations using
one sparse index mask. Only its observed labels enter each score. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
open scoped Classical
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem score_ext {J : Finset α} (m : ℕ) {f g : α → β} (agree : ∀ i∈J,f i=g i) :
    sparseScore m f J=sparseScore m g J := by
  unfold sparseScore estimate
  rw [image_congr agree]
  apply sum_congr rfl
  intro y _
  congr 2
  exact filter_congr fun i hi ↦ by rw [agree i hi]

theorem many_queries (V : Finset α) (Q : Finset γ) (I : γ → Finset α) (f : γ → α → β)
    (H : ℕ) (sub : ∀ i∈Q,I i⊆V) (long : ∀ i∈Q,H≤(I i).card) {m : ℕ} (hm : 0<m) :
    chance V (sampleRate m) (fun J ↦ ∃ i∈Q,(I i).card*tolerance m≤
      |sparseScore m (f i) (J∩I i)-((I i).image (f i)).card|)
      ≤Q.card*(2*Real.exp (-(H:ℝ)/noiseScale m)) := by
  have s0 : 0≤sampleRate m := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by exact_mod_cast hm)).mpr (by exact_mod_cast hm)
  refine (finite_union V Q s0 s1 _).trans ?_
  calc
    _ ≤ ∑ _i∈Q,(2*Real.exp (-(H:ℝ)/noiseScale m)) := sum_le_sum fun i hi ↦ by
      have p := chance_project (sub i hi) (sampleRate m) (fun J ↦ (I i).card*tolerance m≤
        |sparseScore m (f i) J-((I i).image (f i)).card|)
      apply p.trans_le ((sparse_failure (I i) (f i) hm).trans ?_)
      have h : (H:ℝ)≤(I i).card := by exact_mod_cast long i hi
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h)
        (by positivity : (0:ℝ)≤noiseScale m))) (by norm_num)
    _ = _ := by simp

theorem size_steps (V : Finset α) : boundedSteps V (fun J ↦ (J.card:ℝ)) 1 := by
  intro J _ i _ fresh
  change |((insert i J).card:ℝ)-J.card|≤1
  rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]

theorem oversize (V : Finset α) {m : ℕ} (hm : 0<m) :
    chance V (sampleRate m) (fun J ↦ 2*V.card*sampleRate m≤(J.card:ℝ))≤
      Real.exp (-(V.card:ℝ)*(sampleRate m)^2/4) := by
  have s0 : 0≤sampleRate m := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by exact_mod_cast hm)).mpr (by exact_mod_cast hm)
  have h := upper_tail V s0 s1 (by norm_num : (1:ℝ)≤1) s0 s1 _ (size_steps V)
  simpa only [mean_size,←two_mul,mul_assoc,one_pow,mul_one] using h

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.score_ext
#print axioms Erdos478.ThinnedImages.many_queries
#print axioms Erdos478.ThinnedImages.size_steps
#print axioms Erdos478.ThinnedImages.oversize
