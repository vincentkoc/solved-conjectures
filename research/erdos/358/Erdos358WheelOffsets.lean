import Mathlib

/-! The first positive residues coprime to a wheel modulus, in increasing order. -/

open Finset

namespace Erdos358Wheel

noncomputable def offset (W i : ℕ) : ℕ := Nat.nth (fun z => 0 < z ∧ W.Coprime z) i

theorem infinite_offsets {W : ℕ} (h : 0 < W) :
    (Set.ofPred fun z : ℕ => 0 < z ∧ W.Coprime z).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  refine ⟨W*(N+1)+1, ⟨by positivity, ?_⟩, ?_⟩
  · rw [Nat.coprime_mul_left_add_right]
    simp
  · have := Nat.le_mul_of_pos_left (N+1) h
    omega

theorem offset_spec {W : ℕ} (h : 0 < W) (i : ℕ) :
    0 < offset W i ∧ W.Coprime (offset W i) :=
  Nat.nth_mem_of_infinite (infinite_offsets h) i

theorem offset_strictMono {W : ℕ} (h : 0 < W) : StrictMono (offset W) :=
  Nat.nth_strictMono (infinite_offsets h)

/-- Every allowable positive distance up to the i-th occurs within that prefix. -/
theorem offset_prefix {W : ℕ} (h : 0 < W) {i z : ℕ} (hz : z ≤ offset W i) :
    (0 < z ∧ W.Coprime z) ↔ ∃ j ≤ i, offset W j = z := by
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := fun v => 0 < v ∧ W.Coprime v) hv
    exact ⟨j, (offset_strictMono h).le_iff_le.mp (hj.trans_le hz), hj⟩
  · rintro ⟨j, _, rfl⟩
    exact offset_spec h j

end Erdos358Wheel

#print axioms Erdos358Wheel.offset_prefix
