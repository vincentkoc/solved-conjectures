import Green51PhysicalPopularRows
import Mathlib.Tactic

/-! # Counting deficient rows across all graph samples -/

open scoped Pointwise

open Finset
namespace Green51PopularGraphDimensions
open scoped Classical

noncomputable def bad_rows {T X : Type*} (A : Finset X) (r : T→X→ℕ) (v q : ℕ) (f : T) : Finset X :=
  A.filter fun a => v*r f a<q

noncomputable def scarce_samples {T X : Type*} [Fintype T] (A : Finset X) (r : T→X→ℕ) (v q : ℕ) : Finset T :=
  univ.filter fun f => 2*v*(∑ a∈A, r f a)<A.card*q

theorem shortage_rows {T X : Type*} [Fintype T] (A : Finset X) (r : T→X→ℕ)
    (v q : ℕ) {f : T} (hf : f∈scarce_samples A r v q) : A.card≤2*(bad_rows A r v q f).card := by
  classical
  let G := A.filter fun a => ¬v*r f a<q
  have part : (bad_rows A r v q f).card+G.card=A.card := by
    exact card_filter_add_card_filter_not ..
  have weight : G.card*q≤v*∑ a∈A, r f a := calc
    _ = ∑ _a∈G, q := by simp
    _ ≤ ∑ a∈G, v*r f a := sum_le_sum fun a ha => Nat.le_of_not_gt (mem_filter.mp ha).2
    _ ≤ ∑ a∈A, v*r f a := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
    _ = _ := (mul_sum ..).symm
  have short := (mem_filter.mp hf).2
  change 2*v*(∑ a∈A, r f a)<A.card*q at short
  by_contra! h
  have enough : A.card≤2*G.card := by omega
  nlinarith only [short,weight,Nat.mul_le_mul_right q enough]

theorem transpose_bad {T X : Type*} [Fintype T] (A : Finset X) (r : T→X→ℕ) (v q : ℕ) :
    (∑ f : T, (bad_rows A r v q f).card)=∑ a∈A, (univ.filter fun f : T => v*r f a<q).card := by
  classical
  simp only [bad_rows,card_filter]
  rw [sum_comm]

theorem shortage_count {T X : Type*} [Fintype T] (A : Finset X) (r : T→X→ℕ) (v q K : ℕ)
    (pos : 0<A.card) (rows : ∀ a∈A, q*(univ.filter fun f : T => v*r f a<q).card≤K) :
    q*(scarce_samples A r v q).card≤2*K := by
  classical
  let S := scarce_samples A r v q
  have first : S.card*A.card≤2*∑ f : T, (bad_rows A r v q f).card := calc
    _ = ∑ _f∈S, A.card := by simp
    _ ≤ ∑ f∈S, 2*(bad_rows A r v q f).card := sum_le_sum fun f hf => shortage_rows A r v q hf
    _ ≤ ∑ f : T, 2*(bad_rows A r v q f).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
    _ = _ := (mul_sum ..).symm
  have second : q*(∑ f : T, (bad_rows A r v q f).card)≤A.card*K := by
    rw [transpose_bad,mul_sum]
    simpa using sum_le_sum rows
  apply Nat.le_of_mul_le_mul_right _ pos
  change q*S.card*A.card≤2*K*A.card
  nlinarith only [Nat.mul_le_mul_left q first,second]

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.bad_rows
#print axioms Green51PopularGraphDimensions.scarce_samples
#print axioms Green51PopularGraphDimensions.shortage_rows
#print axioms Green51PopularGraphDimensions.transpose_bad
#print axioms Green51PopularGraphDimensions.shortage_count
