import Green53LocalizedRankRate
import Green53GrowingShiftScales
import Green53TypicalCentralDifferences
import Green53DyadicBasisThreshold

/-! # All differences at the last possible radius for a growing number of bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53GrowingBasisCovers
namespace Green53GrowingShiftPairs
open scoped Classical

theorem growing_pairs (n K : ℕ) (large : shift_threshold K≤n) :
    (univ.filter fun b : Fin K → Frame n => ¬rich_differences b).card * 2^(n/32) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  obtain ⟨M,r,t,u,pos,num,choices,bins,rare,short,dense,space,budget⟩ := shift_parameters K n large
  letI : NeZero M := ⟨Nat.ne_of_gt pos⟩
  have rate := growing_failure_rate (M:=M) num choices bins rare short
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) rate
  intro b hb
  by_contra notmem
  rcases not_or.mp (fun h => notmem (mem_union.mpr h)) with ⟨free,caps⟩
  apply (mem_filter.mp hb).2
  intro c y
  exact bin_witnesses b (fun i => b i (c i)) y
    (by by_contra h; exact free (mem_filter.mpr ⟨mem_univ _,h⟩)) caps dense space (by omega) budget

theorem threshold_transfer (K : ℕ) : shift_threshold K ≤ 33554432*dimension_threshold K := by
  have q : growing_scale (1024*(K+1)) ≤ 2048*growing_scale K := by dsimp [growing_scale]; omega
  have l : (K+1).log2+12 ≤ 8*((K+1).log2+2) := by omega
  have z := Nat.mul_le_mul l (Nat.pow_le_pow_left q 2)
  dsimp [shift_threshold,dimension_threshold]
  nlinarith only [z]

theorem paired_count_window (n : ℕ) (large : dimension_threshold 1 ≤ n/33554432) :
    ∃ K : ℕ, 1≤K ∧ n < 1125899906842624*(n.log2+2)*K^2 ∧
      (univ.filter fun b : Fin K → Frame n => ¬rich_differences b).card * 2^(n/32) ≤
        Fintype.card (Fin K → Frame n) := by
  let m := n/33554432
  obtain ⟨hk,th,bnd⟩ := count_window m large
  let K := maximal_count m
  have transfer : shift_threshold K≤n := (threshold_transfer K).trans
    (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0<33554432)).mp th)
  have logle : m.log2 ≤ n.log2 := by
    have nm : 0 < m := (by decide : 0<dimension_threshold 1).trans_le large
    have nn := nm.trans_le (Nat.div_le_self n 33554432)
    exact (Nat.le_log2 (Nat.ne_of_gt nn)).mpr ((Nat.log2_self_le (Nat.ne_of_gt nm)).trans (Nat.div_le_self n 33554432))
  have first : n < (m+1)*33554432 := (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self m)
  have upper := Nat.mul_le_mul_right 33554432 (show m+1≤33554432*(m.log2+2)*K^2 by exact bnd)
  have more := Nat.mul_le_mul_right (K^2) (Nat.mul_le_mul_left 33554432 (Nat.add_le_add_right logle 2))
  refine ⟨K,hk,?_,growing_pairs n K transfer⟩
  calc
    n < (m+1)*33554432 := first
    _ ≤ _ := upper
    _ ≤ (33554432*(n.log2+2)*K^2)*33554432 := Nat.mul_le_mul_right _ more
    _ = _ := by ring

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.growing_pairs
#print axioms Green53GrowingShiftPairs.threshold_transfer
#print axioms Green53GrowingShiftPairs.paired_count_window
