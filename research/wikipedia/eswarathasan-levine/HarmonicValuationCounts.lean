import HarmonicValuationBlocks
import Mathlib.Data.Nat.Count

/-! # Cumulative harmonic valuation counts and their digit cylinders -/

open Finset
open scoped Classical

namespace EswarathasanLevineConjecture.ValuationLevels

noncomputable def tailCount (p k N : ℕ) : ℕ := by
  classical
  exact Nat.count (fun n => (k:ℤ)+1≤defect p n) N

theorem cylinder_count {p k a : ℕ} (hp : p.Prime) (lo : p^k≤a) (hi : a<p^(k+1))
    (j : ℕ) :
    tailCount p k ((a+1)*p^j) = tailCount p k (a*p^j) +
      if a∈harmonicNumDivisibleSet p then p^j else 0 := by
  classical
  let d := p^j
  have hd : 0<d := pow_pos hp.pos _
  have step (t : ℕ) (ht : t<d) :
      (k:ℤ)+1≤defect p (a*d+t) ↔ a∈harmonicNumDivisibleSet p := by
    have l : p^(k+j)≤a*d+t := by rw [pow_add]; exact (Nat.mul_le_mul_right d lo).trans (by omega)
    have u : a*d+t<p^(k+j+1) := by
      rw [show k+j+1=k+1+j by omega, pow_add]
      calc
        _ < (a+1)*d := by rw [Nat.add_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right d hi
    have hh := leading_digits hp l u
    change _ ↔ (a*d+t)/d∈harmonicNumDivisibleSet p at hh
    simpa [Nat.mul_comm a d,Nat.mul_add_div hd,Nat.div_eq_of_lt ht] using hh
  change tailCount p k ((a+1)*d)=tailCount p k (a*d)+_
  rw [Nat.add_mul,Nat.one_mul]
  unfold tailCount
  rw [Nat.count_add]
  congr 1
  by_cases ha : a∈harmonicNumDivisibleSet p
  · rw [if_pos ha]
    exact Nat.count_iff_forall.mpr fun t ht => (step t ht).mpr ha
  · rw [if_neg ha]
    exact Nat.count_iff_forall_not.mpr fun t ht he => ha ((step t ht).mp he)

theorem scale_count {p : ℕ} (hp : p.Prime) (k j : ℕ) :
    tailCount p k (p^(k+j+1))=tailCount p k (p^(k+j))+(prefixes p k).card*p^j := by
  classical
  rw [←block_count hp]
  unfold tailCount
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  have h : p^(k+j)≤p^(k+j+1) := Nat.pow_le_pow_right hp.pos (by omega)
  have parts := Finset.Ico_union_Ico_eq_Ico (α:=ℕ) (Nat.zero_le (p^(k+j))) h
  rw [Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range] at parts
  rw [←parts,Finset.filter_union,Finset.card_union_of_disjoint]
  · rfl
  · apply Finset.disjoint_filter_filter
    exact Finset.disjoint_left.mpr fun n hn h' => (Finset.mem_range.mp hn).not_ge (Finset.mem_Ico.mp h').1

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.cylinder_count
#print axioms EswarathasanLevineConjecture.ValuationLevels.scale_count
