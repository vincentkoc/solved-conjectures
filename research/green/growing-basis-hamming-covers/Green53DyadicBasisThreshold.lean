import Green53GrowingBasisThreshold

/-! # The number of usable bases in every sufficiently large dimension -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53GrowingBasisCovers

def maximal_count (n : ℕ) := Nat.findGreatest (fun K => dimension_threshold K≤n) n

theorem count_window (n : ℕ) (large : dimension_threshold 1≤n) :
    1 ≤ maximal_count n ∧ dimension_threshold (maximal_count n)≤n ∧
      n < 33554432*(n.log2+2)*(maximal_count n)^2 := by
  let K := maximal_count n
  have hn : 1≤n := (by decide : 1≤dimension_threshold 1).trans large
  have hk : 1≤K := Nat.le_findGreatest hn large
  have size : dimension_threshold K≤n := Nat.findGreatest_spec (P:=fun j => dimension_threshold j≤n) hn large
  have fast (j : ℕ) : j+2≤dimension_threshold j := by
    dsimp [dimension_threshold,growing_scale]
    have h : 2≤(j+1).log2+2 := by omega
    have z := Nat.mul_le_mul_right ((1024*(j+1))^2) (Nat.mul_le_mul_left 2 h)
    nlinarith [Nat.zero_le (j*j)]
  have small := (fast K).trans size
  have next : n < dimension_threshold (K+1) := Nat.lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=fun i => dimension_threshold i≤n) (k:=K+1) (n:=n)
      (show K<K+1 by omega) (by omega))
  have logle : (K+1+1).log2≤n.log2 := (Nat.le_log2 (by omega : n≠0)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  have step : (K+1+1)^2≤(4*K)^2 := Nat.pow_le_pow_left (by omega) 2
  have mul := Nat.mul_le_mul (Nat.add_le_add_right logle 2) step
  have ub : dimension_threshold (K+1) ≤ 33554432*(n.log2+2)*K^2 := by
    dsimp [dimension_threshold,growing_scale]
    nlinarith only [mul]
  exact ⟨hk,size,next.trans_le ub⟩

theorem radius_above_root (K n : ℕ) (large : dimension_threshold K≤n) :
    n.sqrt ≤ n/growing_scale K := by
  let Q := growing_scale K
  have hQ : 0<Q := by dsimp [Q,growing_scale]; positivity
  have small : Q^2≤n := by
    have e : 1≤2*((K+1).log2+2) := by omega
    exact (by simpa using Nat.mul_le_mul_right (Q^2) e : Q^2≤2*((K+1).log2+2)*Q^2).trans large
  have le : Q≤n.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using small)
  apply (Nat.le_div_iff_mul_le hQ).mpr
  exact (Nat.mul_le_mul_left _ le).trans (Nat.sqrt_le n)

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.maximal_count
#print axioms Green53GrowingBasisCovers.count_window
#print axioms Green53GrowingBasisCovers.radius_above_root
