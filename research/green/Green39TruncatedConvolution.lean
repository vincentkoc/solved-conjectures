import Mathlib

/-!
# Truncating additive representation counts

These identities implement the set split in Pollard's extension of the Cauchy–Davenport theorem.
-/

open Finset
open scoped Pointwise

namespace Green39TruncatedConvolution

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The number of ordered representations, counted up to a per-residue cap. -/
def mass (t : ℕ) (A B : Finset G) : ℕ := ∑ x : G, min t (A.addConvolution B x)

omit [Fintype G] in
theorem comm (A B : Finset G) (z : G) : A.addConvolution B z = B.addConvolution A z := by
  apply Finset.card_equiv (Equiv.prodComm G G)
  simp [and_comm, add_comm]

theorem total (A B : Finset G) : ∑ z : G, A.addConvolution B z = A.card * B.card := by
  classical
  simp only [addConvolution, card_filter]
  rw [sum_comm]
  simp

omit [Fintype G] in
theorem left_union {A B : Finset G} (D : Finset G) (z : G) (h : Disjoint A B) :
    (A ∪ B).addConvolution D z = A.addConvolution D z + B.addConvolution D z := by
  simp only [← card_inter_vadd_neg]
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact h.mono inter_subset_left inter_subset_left

omit [Fintype G] in
theorem right_union (A : Finset G) {B D : Finset G} (z : G) (h : Disjoint B D) :
    A.addConvolution (B ∪ D) z = A.addConvolution B z + A.addConvolution D z := by
  rw [comm A (B ∪ D), left_union _ _ h, comm B A, comm D A]

omit [Fintype G] in
theorem transform (A D : Finset G) (z : G) :
    A.addConvolution D z = (A ∪ D).addConvolution (A ∩ D) z +
      (A \ D).addConvolution (D \ A) z := by
  let C := A ∩ D
  let X := A \ D
  let Y := D \ A
  have xc : Disjoint X C := by dsimp [X, C]; exact disjoint_left.mpr (by simp +contextual)
  have yc : Disjoint Y C := by dsimp [Y, C]; exact disjoint_left.mpr (by simp +contextual)
  have xy : Disjoint X Y := by dsimp [X, Y]; exact disjoint_left.mpr (by simp +contextual)
  have a : A = X ∪ C := by ext; simp [X, C]; tauto
  have d : D = Y ∪ C := by ext; simp [Y, C]; tauto
  have u : A ∪ D = (X ∪ Y) ∪ C := by ext; simp [X, Y, C]; tauto
  change A.addConvolution D z = (A ∪ D).addConvolution C z + X.addConvolution Y z
  rw [u, a, d, left_union _ _ xc, right_union _ _ yc, right_union _ _ yc,
    left_union _ _ (disjoint_union_left.mpr ⟨xc, yc⟩), left_union _ _ xy, comm C Y]
  omega

theorem translate (t : ℕ) (A B : Finset G) (e : G) : mass t A (e +ᵥ B) = mass t A B := by
  unfold mass
  calc
    _ = ∑ x : G, min t (A.addConvolution B (-e+x)) := by
      apply sum_congr rfl
      intro x _
      rw [comm A (e +ᵥ B), vadd_addConvolution_eq_addConvolution_neg_add, comm B A]
    _ = _ := Equiv.sum_comp (Equiv.addLeft (-e)) (fun x => min t (A.addConvolution B x))

#print axioms transform
#print axioms translate

end Green39TruncatedConvolution
