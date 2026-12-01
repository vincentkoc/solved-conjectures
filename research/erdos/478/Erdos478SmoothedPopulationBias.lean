import Erdos478SmoothedFiberExpectation

/-! The smoothed support estimator has absolute bias at most the
geometric mean of population and support sizes times (1−s)^(k+1). -/
namespace Erdos478.BinomialReadout
open Finset SampledRepeats
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem support_bias (V : Finset α) (f : α → β) {s : ℝ} (pos : 0<s) (hi : s≤1) (k : ℕ) :
    |weighted V s (estimate s k f)-(V.image f).card|≤(1-s)^(k+1)*Real.sqrt ((V.image f).card*(V.card:ℝ)) := by
  classical
  let b (y : β) := (V.filter (fun i ↦ f i=y)).card
  have sumB : (∑ y∈V.image f,(b y:ℝ))=V.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=V) (t:=V.image f) (f:=f) (fun i hi ↦ mem_image_of_mem _ hi)).symm
  have cs := sum_mul_sq_le_sq_mul_sq (V.image f) (fun _ ↦ (1:ℝ)) (fun y ↦ Real.sqrt (b y))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Real.sq_sqrt (Nat.cast_nonneg _),sumB] at cs
  have root := Real.le_sqrt_of_sq_le cs
  rw [estimate_mean]
  have ones : ((V.image f).card:ℝ)=∑ _y∈V.image f,(1:ℝ) := by simp
  conv_lhs => rw [ones,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ y∈V.image f,(1-s)^(k+1)*Real.sqrt (b y) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨i,hin,rfl⟩ := mem_image.mp hy
      exact fiber_bias pos hi k (card_pos.mpr ⟨i,mem_filter.mpr ⟨hin,rfl⟩⟩)
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left root (pow_nonneg (sub_nonneg.mpr hi) _)

theorem population_bias (V : Finset α) (f : α → β) {s : ℝ} (pos : 0<s) (hi : s≤1) (k : ℕ) :
    |weighted V s (estimate s k f)-(V.image f).card|≤(1-s)^(k+1)*V.card := by
  apply (support_bias V f pos hi k).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hi) _)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨Nat.cast_nonneg _,by rw [sq];exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_image_le (s:=V) (f:=f))) (Nat.cast_nonneg _)⟩

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.support_bias
#print axioms Erdos478.BinomialReadout.population_bias
