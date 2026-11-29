import Erdos478SparseBandCoefficients

/-! # Bounds for successive elementary symmetric masses -/

namespace Erdos478.SparseBand
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

theorem coeff_step (u : α → ℝ) (s : Finset α) {b : ℝ}
    (bounds : ∀ i∈s, 0≤u i ∧ u i≤b) (h : ℕ) :
    ((∑ i∈s,u i)-(h:ℝ)*b)*coeff u s h ≤ ((h:ℝ)+1)*coeff u s (h+1) ∧
    ((h:ℝ)+1)*coeff u s (h+1) ≤ (∑ i∈s,u i)*coeff u s h := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    cases h <;> simp
  | insert i s fresh ih =>
    have old (j) (hj : j∈s) := bounds j (mem_insert_of_mem hj)
    have iu := bounds i (mem_insert_self ..)
    cases h with
    | zero => simp [coeff_one]
    | succ h =>
      have A := ih old (h+1)
      have B := ih old h
      have nh := coeff_nonneg u s h (fun j hj => (old j hj).1)
      have L := mul_le_mul_of_nonneg_left B.1 iu.1
      have U := mul_le_mul_of_nonneg_left B.2 iu.1
      have gap := mul_nonneg (mul_nonneg iu.1 (sub_nonneg.mpr iu.2)) nh
      have sq := mul_nonneg (mul_self_nonneg (u i)) nh
      simp only [coeff_insert u fresh,sum_insert fresh,Nat.cast_succ] at A ⊢
      constructor
      · nlinarith only [A.1,L,gap]
      · nlinarith only [A.2,U,sq]

#print axioms coeff_step
end
end Erdos478.SparseBand
