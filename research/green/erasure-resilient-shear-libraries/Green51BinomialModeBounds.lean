import Green51TraceHammingBallMass
import Mathlib.Data.Nat.Choose.Sum

/-! # The binomial coefficient at its own tilted mean -/

open scoped Pointwise

open Finset
open scoped BigOperators

namespace Green51ShearErasureCodes

def weightedTerm (n k r : ℕ) : ℕ := k^r*(n-k)^(n-r)*n.choose r

theorem adjacent_terms {n k r : ℕ} (room : r<n) :
    weightedTerm n k (r+1)*((r+1)*(n-k))=weightedTerm n k r*((n-r)*k) := by
  have gap : n-r=(n-(r+1))+1 := by omega
  calc
    _ = k^r*(n-k)^(n-r)*k*(n.choose (r+1)*(r+1)) := by
      unfold weightedTerm
      rw [pow_succ,gap,pow_succ]
      ring
    _ = _ := by rw [Nat.choose_succ_right_eq];unfold weightedTerm;ring

theorem mode (n k : ℕ) (interior : k<n) (r : ℕ) (room : r ≤ n) :
    weightedTerm n k r ≤ weightedTerm n k k := by
  have L (i : ℕ) : 0<(i+1)*(n-k) := Nat.mul_pos (by omega) (by omega)
  by_cases side : r ≤ k
  · clear room
    induction side using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right (c:=(i+1)*(n-k)) _ (L i)
      rw [adjacent_terms (by omega : i<n)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (by omega : i+1 ≤ k) (by omega : n-k ≤ n-i)).trans_eq (Nat.mul_comm _ _))
  · have falling (i : ℕ) (hi : k ≤ i) (hn : i < n) :
        weightedTerm n k (i+1) ≤ weightedTerm n k i := by
      apply Nat.le_of_mul_le_mul_right (c:=(i+1)*(n-k)) _ (L i)
      rw [adjacent_terms hn]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (by omega : n-i ≤ n-k) (by omega : k ≤ i+1)).trans_eq (Nat.mul_comm _ _))
    have chain (j : ℕ) : k+j ≤ n → weightedTerm n k (k+j) ≤ weightedTerm n k k := by
      induction j with
      | zero => simp
      | succ j ih =>
        intro fit
        exact (falling (k+j) (by omega) (by omega)).trans (ih (by omega))
    have eq : k+(r-k)=r := by omega
    exact eq ▸ chain (r-k) (by omega)

theorem peak_bounds (n k : ℕ) (interior : k<n) :
    weightedTerm n k k ≤ n^n ∧ n^n ≤ (n+1)*weightedTerm n k k := by
  have sum : ∑ r∈range (n+1),weightedTerm n k r=n^n := by
    calc
      _ = (k+(n-k))^n := (add_pow k (n-k) n).symm
      _ = _ := by rw [Nat.add_sub_of_le interior.le]
  rw [←sum]
  constructor
  · exact single_le_sum (fun r _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · calc
      _ ≤ ∑ _r∈range (n+1),weightedTerm n k k := by
        apply sum_le_sum
        intro r hr
        exact mode n k interior r (by have := mem_range.mp hr;omega)
      _ = _ := by simp

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.weightedTerm
#print axioms Green51ShearErasureCodes.adjacent_terms
#print axioms Green51ShearErasureCodes.mode
#print axioms Green51ShearErasureCodes.peak_bounds
