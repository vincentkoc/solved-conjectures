import GoormaghtighSquareConvolution

/-! # Squaring a finite approximation to an odd-length repunit -/

namespace Goormaghtigh.OddLength
open Finset

theorem truncation_sum (x k : ℕ) : truncation x k =
    ∑ i ∈ range (k+1), coeff i*(x:ℚ)^(k-i) := by
  induction k with
  | zero => norm_num [truncation,numerator,scale,coeff]
  | succ k ih =>
    rw [truncation_succ,ih,mul_sum,sum_range_succ _ (k+1)]
    simp only [Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show k+1-i=k-i+1 by have := mem_range.mp hi;omega,pow_succ]
    ring

private def triangle (n : ℕ) : Finset (ℕ × ℕ) := (range (n+1)).biUnion antidiagonal

private theorem triangle_mem {n : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle n ↔ p.1+p.2≤n := by
  constructor
  · intro h
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp h
    have : p.1+p.2=t := by simpa using hp
    have := mem_range.mp ht
    omega
  · intro h
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),by simp⟩

private def weight (x k : ℕ) (p : ℕ × ℕ) : ℚ :=
  coeff p.1*coeff p.2*(x:ℚ)^(2*k-(p.1+p.2))

private theorem triangle_sum (x k n : ℕ) : ∑ p ∈ triangle n, weight x k p =
    ∑ t ∈ range (n+1), (x:ℚ)^(2*k-t) := by
  rw [triangle,sum_biUnion]
  · apply sum_congr rfl
    intro t _
    rw [← one_mul ((x:ℚ)^(2*k-t)),← convolution t,sum_mul]
    apply sum_congr rfl
    intro p hp
    have h : p.1+p.2=t := by simpa using hp
    simp only [weight,h]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    have a : p.1+p.2=i := by simpa using hp
    have b : p.1+p.2=j := by simpa using hq
    exact hij (a.symm.trans b)

private theorem square_sum (x k : ℕ) : truncation x k ^ 2 =
    ∑ p ∈ (range (k+1)).product (range (k+1)), weight x k p := by
  rw [sq,truncation_sum,sum_mul_sum,Finset.product_eq_sprod,Finset.sum_product (range (k+1)) (range (k+1)) (weight x k)]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have e : k-i+(k-j)=2*k-(i+j) := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  dsimp [weight]
  rw [← e,pow_add]
  ring

/-- The discarded part of the square is bounded by the bottom k digits. -/
theorem square_bounds (x k : ℕ) :
    truncation x k ^ 2 ≤ (repunit x (2*k+1):ℚ) ∧
    (repunit x (2*k+1):ℚ) ≤ truncation x k ^ 2+repunit x k := by
  let B := (range (k+1)).product (range (k+1))
  have weights (p) : 0≤weight x k p := by dsimp [weight,coeff];positivity
  have lo : triangle k ⊆ B := by
    intro p hp
    have h := triangle_mem.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hi : B ⊆ triangle (2*k) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    apply triangle_mem.mpr
    have := mem_range.mp a
    have := mem_range.mp b
    omega
  have small := sum_le_sum_of_subset_of_nonneg lo (fun p _ _ ↦ weights p)
  have big := sum_le_sum_of_subset_of_nonneg hi (fun p _ _ ↦ weights p)
  rw [triangle_sum] at small big
  change _ ≤ ∑ p ∈ (range (k+1)).product (range (k+1)), weight x k p at small
  change ∑ p ∈ (range (k+1)).product (range (k+1)), weight x k p ≤ _ at big
  rw [←square_sum] at small big
  have refl (n : ℕ) : (∑ i ∈ range (n+1), (x:ℚ)^(n-i))=repunit x (n+1) := by
    unfold repunit
    push_cast
    exact sum_range_reflect _ _
  refine ⟨big.trans_eq (refl _),?_⟩
  rw [←refl]
  have len : 2*k+1=(k+1)+k := by omega
  rw [len,sum_range_add]
  apply add_le_add small
  unfold repunit
  push_cast
  rw [←sum_range_reflect (fun i ↦ (x:ℚ)^i) k]
  apply Eq.le
  apply sum_congr rfl
  intro i hi'
  congr 1
  have := mem_range.mp hi'
  omega

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.truncation_sum
#print axioms Goormaghtigh.OddLength.square_bounds
