import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Clearing the denominators of a weighted sum of translates of the reciprocal map. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial
noncomputable section

def numerator {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → ℤ) (x : Fin s → R) : R[X] :=
  ∑ i, C (a i : R) * ∏ j ∈ univ.erase i, (X + C (x j))

theorem map_numerator {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {s : ℕ} (a : Fin s → ℤ) (x : Fin s → R) :
    (numerator a x).map φ = numerator a (fun i => φ (x i)) := by
  simp [numerator,Polynomial.map_sum,Polynomial.map_prod]

theorem eval_numerator {K : Type*} [Field K] {s : ℕ} (a : Fin s → ℤ) (x : Fin s → K)
    (t : K) : (numerator a x).eval t =
      ∑ i, (a i : K) * ∏ j ∈ univ.erase i, (t + x j) := by
  simp [numerator,eval_finsetSum,eval_prod]

theorem eval_at_pole {K : Type*} [Field K] {s : ℕ} (a : Fin s → ℤ) (x : Fin s → K)
    (i : Fin s) : (numerator a x).eval (-x i) =
      (a i : K) * ∏ j ∈ univ.erase i, (-x i + x j) := by
  rw [eval_numerator]
  apply sum_eq_single i
  · intro j _ ne
    have zero : ∏ l ∈ univ.erase j, (-x i + x l) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨ne.symm, mem_univ _⟩) (neg_add_cancel _)
    rw [zero,mul_zero]
  · simp

theorem numerator_ne_zero {K : Type*} [Field K] [CharZero K] {s : ℕ}
    (a : Fin s → ℤ) (x : Fin s → K) (non : a ≠ 0) (inj : Function.Injective x) :
    numerator a x ≠ 0 := by
  obtain ⟨i,ai⟩ : ∃ i, a i ≠ 0 := by simpa [funext_iff] using non
  intro h
  have ev := eval_at_pole a x i
  rw [h,eval_zero] at ev
  apply (mul_ne_zero (Int.cast_ne_zero.mpr ai) (prod_ne_zero_iff.mpr ?_)) ev.symm
  intro j hj eq
  have same : x j = x i := by linear_combination eq
  exact (mem_erase.mp hj).1 (inj same)

theorem cleared_reciprocals {K : Type*} [Field K] {s : ℕ} (a : Fin s → ℤ)
    (x : Fin s → K) (t : K) (ok : ∀ i,t + x i ≠ 0) :
    (numerator a x).eval t = (∏ j, (t + x j)) * ∑ i, (a i : K) / (t + x i) := by
  rw [eval_numerator,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←mul_prod_erase univ (fun j => t+x j) (mem_univ i)]
  field_simp [ok]

#print axioms map_numerator
#print axioms eval_at_pole
#print axioms numerator_ne_zero
#print axioms cleared_reciprocals
end
end Erdos478.ProjectiveErasures
