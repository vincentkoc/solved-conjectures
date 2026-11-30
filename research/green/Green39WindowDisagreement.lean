import Green39WindowCoarea
import Green39CyclicEndCatalogue

/-! # Disagreements between a cyclic set and its window thresholds -/

open Finset Green39ProgressionErosion Green39CyclicLevelCounts Green39WindowCoarea
open Green39CyclicBoundaryCode Green39CyclicEndCatalogue
open scoped Classical Pointwise

namespace Green39WindowDisagreement

variable {p : ℕ} [NeZero p]

def disagree (T : Finset (ZMod p)) (x y : ZMod p) : ℕ := if (x∈T ↔ y∈T) then 0 else 1

def edits (T S : Finset (ZMod p)) := (T \ S) ∪ (S \ T)

theorem total (T : Finset (ZMod p)) (v : ZMod p) :
    ∑ x, disagree T x (x+v) = 2*(ends T v).card := by
  have edge (x : ZMod p) : disagree T x (x+v) = hit (boundary T v) (x+v) := by
    have tr : x+v∈v +ᵥ T ↔ x∈T := by rw [add_comm x v]; simp [← vadd_eq_add]
    by_cases a : x∈T <;> by_cases b : x+v∈T <;> simp [disagree,hit,boundary,tr,a,b]
  simp_rw [edge]
  have shift := Equiv.sum_comp (Equiv.addRight v) (hit (boundary T v))
  change ∑ x, hit (boundary T v) (x+v) = ∑ x, hit (boundary T v) x at shift
  rw [shift, ends_defect, ← Green39CyclicBoundaryCode.size T v]
  simp [hit]

omit [NeZero p] in
theorem inside_outside (T : Finset (ZMod p)) (x d : ZMod p) (N : ℕ) :
    ∑ i ∈ range N, disagree T x (x+i • d) =
      if x∈T then N-window T d N x else window T d N x := by
  by_cases hx : x∈T
  · rw [if_pos hx]
    have per (i : ℕ) : disagree T x (x+i • d) + hit T (x+i • d) = 1 := by
      by_cases hi : x+i • d∈T <;> simp_all [disagree,hit]
    have eq : (∑ i ∈ range N, disagree T x (x+i • d)) + window T d N x = N := by
      simp only [window, ← sum_add_distrib, per, sum_const, card_range, smul_eq_mul, mul_one]
    omega
  · rw [if_neg hx]
    exact sum_congr rfl fun i _ => by
      by_cases hi : x+i • d∈T <;> simp_all [disagree,hit]

theorem edit_bound (T : Finset (ZMod p)) (d : ZMod p) {n j E : ℕ}
    (lo : n ≤ j) (hi : j < 3*n) (small : ∀ i < 4*n, (ends T (i • d)).card ≤ E) :
    n*(edits T (level (window T d (4*n)) j)).card ≤ 8*n*E := by
  let S := level (window T d (4*n)) j
  have cost (x : ZMod p) : n*hit (edits T S) x ≤
      ∑ i ∈ range (4*n), disagree T x (x+i • d) := by
    rw [inside_outside]
    by_cases ht : x∈T <;> by_cases hw : j < window T d (4*n) x <;>
      simp [edits,hit,S,level,ht,hw] <;> omega
  have count : ∑ x, hit (edits T S) x = (edits T S).card := by simp [hit]
  change n*(edits T S).card ≤ _
  rw [←count, mul_sum]
  calc
    _ ≤ _ := sum_le_sum fun x _ => cost x
    _ = ∑ i ∈ range (4*n), 2*(ends T (i • d)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => total T (i • d)
    _ ≤ ∑ _i ∈ range (4*n), 2*E := sum_le_sum fun i hi => Nat.mul_le_mul_left _ (small i (mem_range.mp hi))
    _ = _ := by simp; ring

#print axioms total
#print axioms inside_outside
#print axioms edit_bound

end Green39WindowDisagreement
