import Green77TourTriangleMinimum
import Green77TurnDeficit

/-! Every cyclic listing of distinct vertices in the unit disk bounds the
canonical Heilbronn minimum by a cubic expression in its total chord turn.
At a fixed mean turn the variance imposes an additional loss. -/

open Finset Green77EarProductMeans Green77ChordTurnPerimeter
  Green77TourTriangleMinimum Green77TurnDeficit
open scoped EuclideanGeometry

namespace Green77HeilbronnTurnBudget

variable {n : ℕ} [NeZero n]

theorem variance_bound (hn : 3≤n) (S : Finset ℝ²) (p : ZMod n → ℝ²)
    (inj : Function.Injective p) (mem : ∀ i,p i∈S) (disk : ∀ i,‖p i‖≤1) :
    (2*Erdos507.minTriangleArea S)^2 ≤ (mean (turn next p))^6 *
      (1-((mean (turn next p))^2+variance (turn next p))/4) := by
  rw [← second_moment]
  have h := profile hn S p inj mem
  have hl : mean (fun i => ‖edge next p i‖) ≤ mean (turn next p) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [one_mul] using perimeter next p 1 disk
  have regular (i : ZMod n) : edge next p i ≠ 0 := sub_ne_zero.mpr (inj.ne (neighbors hn i).1)
  have short (i : ZMod n) : turn next p i ≤ 2 := calc
    _ ≤ ‖dir next p (next.symm i)‖+‖dir next p i‖ := norm_sub_le _ _
    _ = 2 := by norm_num [dir,NormedSpace.norm_normalize,regular]
  have hv : 0≤1-mean (fun i => turn next p i^2)/4 := by
    rw [← Green77CyclicEarProfile.complement]
    refine div_nonneg (sum_nonneg ?_) (Nat.cast_nonneg _)
    intro i _
    have ht : 0 ≤ turn next p i := norm_nonneg _
    nlinarith only [sq_le_sq' (by linarith : -(2:ℝ)≤turn next p i) (short i)]
  have hl0 : 0 ≤ mean (fun i => ‖edge next p i‖) :=
    div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
  calc
    _ ≤ _ := h
    _ ≤ (mean (turn next p))^4*(mean (turn next p))^2*
        (1-mean (fun i => (turn next p i)^2)/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hl _) (sq_nonneg _)) hv
    _ = _ := by ring

theorem total_turn (hn : 3≤n) (S : Finset ℝ²) (p : ZMod n → ℝ²)
    (inj : Function.Injective p) (mem : ∀ i,p i∈S) (disk : ∀ i,‖p i‖≤1) :
    2*(n:ℝ)^3*Erdos507.minTriangleArea S ≤ (∑ i,turn next p i)^3 := by
  have h := variance_bound hn S p inj mem disk
  rw [← second_moment] at h
  have hv : 0 ≤ mean (fun i => turn next p i^2) :=
    div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have h' : (2*Erdos507.minTriangleArea S)^2 ≤ ((mean (turn next p))^3)^2 := by
    calc
      _ ≤ _ := h
      _ ≤ (mean (turn next p))^6 := mul_le_of_le_one_right (by positivity) (by linarith)
      _ = _ := by ring
  have ht : 0 ≤ mean (turn next p) :=
    div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
  have hle := le_of_sq_le_sq h' (pow_nonneg ht 3)
  simp only [mean,ZMod.card,div_pow] at hle
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have := (le_div_iff₀ (pow_pos hn' 3)).1 hle
  linarith

theorem normalized_lower (hn : 3≤n) (S : Finset ℝ²) (p : ZMod n → ℝ²)
    (inj : Function.Injective p) (mem : ∀ i,p i∈S) (disk : ∀ i,‖p i‖≤1)
    (c : ℝ) (lower : c ≤ (n:ℝ)^2*Erdos507.minTriangleArea S) :
    2*c*n ≤ (∑ i,turn next p i)^3 := by
  calc
    _ ≤ 2*((n:ℝ)^2*Erdos507.minTriangleArea S)*n := by gcongr
    _ = 2*(n:ℝ)^3*Erdos507.minTriangleArea S := by ring
    _ ≤ _ := total_turn hn S p inj mem disk

theorem all_orders (hn : 3≤n) (S : Finset ℝ²)
    (disk : (S : Set ℝ²) ⊆ Metric.closedBall (0:ℝ²) 1) (e : ZMod n ≃ S) :
    2*(n:ℝ)^3*Erdos507.minTriangleArea S ≤
      (∑ i,turn next (fun j => (e j:ℝ²)) i)^3 :=
  total_turn hn S _ (Subtype.val_injective.comp e.injective) (fun i => (e i).property)
    (fun i => by simpa only [Metric.mem_closedBall,dist_zero_right] using disk (e i).property)

end Green77HeilbronnTurnBudget
