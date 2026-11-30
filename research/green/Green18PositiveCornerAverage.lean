import Green18FiniteIndicatorMeans
import Green18AbelianCornerWeights

/-! # Positive density forces a uniform inclusive corner average -/

namespace Green18PositiveCornerAverage

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans
open Green18AbelianCornerWeights SimpleGraph

variable {D : Type*} [AddCommGroup D] [Fintype D] [DecidableEq D]

noncomputable def atRoot (B : Finset (D × D)) (d : D) (x : D × D) : ℝ :=
  bit (x ∈ B ∧ (x.1+d,x.2) ∈ B ∧ (x.1,x.2+d) ∈ B)

noncomputable def count (B : Finset (D × D)) := mean (fun d => mean (atRoot B d))

theorem count_eq (B : Finset (D × D)) : count B = ((triples B).card : ℝ)/(card D:ℝ)^3 := by
  classical
  have hs : (∑ d, ∑ x, atRoot B d x) = ((triples B).card : ℝ) := by
    let F (x y d : D) := bit ((x,y) ∈ B ∧ (x+d,y) ∈ B ∧ (x,y+d) ∈ B)
    have perm : (∑ d, ∑ x, ∑ y, F x y d) = ∑ x, ∑ y, ∑ d, F x y d := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    calc
      _ = ∑ d, ∑ x, ∑ y, F x y d := by simp only [Fintype.sum_prod_type,atRoot,F]
      _ = ∑ x, ∑ y, ∑ d, F x y d := perm
      _ = ∑ t : D × D × D, F t.1 t.2.1 t.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := sum_bit _
  simp only [count,mean,←sum_div,hs,Fintype.card_prod,Nat.cast_mul,div_div]
  congr 1
  ring

noncomputable def coefficient (η : ℝ) := 27 * triangleRemovalBound (η/9)

theorem coeff_pos {η : ℝ} (h : 0<η) : 0<coefficient η :=
  mul_pos (by norm_num) (triangleRemovalBound_pos (by positivity))

theorem affine_bound {η : ℝ} (hη : 0<η) (B : Finset (D × D)) :
    coefficient η * (mass B-η) ≤ count B := by
  have hm := bounded (fun x : D × D => bit (x∈B)) (fun x => bit_bounds _)
  change 0 ≤ mass B ∧ mass B ≤ 1 at hm
  by_cases h : η ≤ mass B
  · rw [mass_eq,Fintype.card_prod,Nat.cast_mul,le_div_iff₀ (by positivity)] at h
    rw [count_eq,le_div_iff₀ (by positivity)]
    calc
      _ ≤ coefficient η * (card D:ℝ)^3 := by
        gcongr
        exact mul_le_of_le_one_right (coeff_pos hη).le (by linarith)
      _ ≤ _ := lower B (by simpa only [sq,mul_assoc] using h)
  · have hn : 0 ≤ count B := (bounded _ (fun d => bounded _ (fun x => bit_bounds _))).1
    exact (mul_nonpos_of_nonneg_of_nonpos (coeff_pos hη).le (by linarith)).trans hn

end Green18PositiveCornerAverage

#print axioms Green18PositiveCornerAverage.affine_bound
