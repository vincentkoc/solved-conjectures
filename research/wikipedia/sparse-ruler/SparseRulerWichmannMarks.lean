import SparseRulerWichmannSpans
import SparseRulerMirrorFraction

/-! Coordinates of the five successive groups of marks in Wichmann's construction. -/
namespace SparseRuler.ReflectionBounds

private theorem mark_block (pre post : List ℕ) (n a k : ℕ) (hk : k ≤ n) :
    pre.sum+k*a ∈ marks (pre++(List.replicate n a++post)) := by
  apply Finset.mem_image.mpr
  refine ⟨pre.length+k,Finset.mem_range.mpr (by simp; omega),?_⟩
  rw [List.take_length_add_append, List.take_append_of_le_length (by simpa using hk),
    List.take_replicate, Nat.min_eq_left hk, List.sum_append, List.sum_replicate_nat]

theorem mark_left_edge (r s v : ℕ) (hv : v ≤ r) :
    v ∈ marks (wichmannGaps r s) := by
  let post := [r+1]++List.replicate r (2*r+1)++List.replicate s (4*r+3)++
    List.replicate (r+1) (2*r+2)++List.replicate r 1
  simpa [post,wichmannGaps,List.append_assoc] using mark_block [] post r 1 v hv

theorem mark_left_rail (r s i : ℕ) (hi : i ≤ r+1) :
    i*(2*r+1) ∈ marks (wichmannGaps r s) := by
  cases i with
  | zero => simpa using mark_left_edge r s 0 (by omega)
  | succ i =>
    let pre := List.replicate r 1++[r+1]
    let post := List.replicate s (4*r+3)++List.replicate (r+1) (2*r+2)++List.replicate r 1
    have h := mark_block pre post r (2*r+1) i (by omega)
    simpa [pre,post,wichmannGaps,List.append_assoc,List.sum_replicate_nat,Nat.succ_mul,
      two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem mark_middle (r s j : ℕ) (hj : j ≤ s) :
    (r+1)*(2*r+1)+j*(4*r+3) ∈ marks (wichmannGaps r s) := by
  let pre := List.replicate r 1++[r+1]++List.replicate r (2*r+1)
  let post := List.replicate (r+1) (2*r+2)++List.replicate r 1
  have h := mark_block pre post s (4*r+3) j hj
  have val : pre.sum=(r+1)*(2*r+1) := by simp [pre]; ring
  rw [val] at h
  simpa [pre,post,wichmannGaps,List.append_assoc] using h

theorem mark_right_rail (r s k : ℕ) (hk : k ≤ r+1) :
    (r+1)*(2*r+1)+s*(4*r+3)+k*(2*r+2) ∈ marks (wichmannGaps r s) := by
  let pre := List.replicate r 1++[r+1]++List.replicate r (2*r+1)++List.replicate s (4*r+3)
  have h := mark_block pre (List.replicate r 1) (r+1) (2*r+2) k hk
  have val : pre.sum=(r+1)*(2*r+1)+s*(4*r+3) := by simp [pre]; ring
  rw [val] at h
  simpa [pre,wichmannGaps,List.append_assoc] using h

theorem mark_right_edge (r s v : ℕ) (hv : v ≤ r) :
    (r+1)*(2*r+1)+s*(4*r+3)+(r+1)*(2*r+2)+v ∈ marks (wichmannGaps r s) := by
  let pre := List.replicate r 1++[r+1]++List.replicate r (2*r+1)++List.replicate s (4*r+3)++
    List.replicate (r+1) (2*r+2)
  have h := mark_block pre [] r 1 v hv
  have val : pre.sum=(r+1)*(2*r+1)+s*(4*r+3)+(r+1)*(2*r+2) := by simp [pre]; ring
  rw [val] at h
  simpa [pre,wichmannGaps,List.append_assoc] using h

#print axioms SparseRuler.ReflectionBounds.mark_left_rail
#print axioms SparseRuler.ReflectionBounds.mark_middle
#print axioms SparseRuler.ReflectionBounds.mark_right_edge
end SparseRuler.ReflectionBounds
