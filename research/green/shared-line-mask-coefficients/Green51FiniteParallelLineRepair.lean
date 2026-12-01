import Green51ParallelFrameContraction

/-! # A finite contraction in terms of omission counts on parallel fibres -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem phase_capacity {A B : Finset K} (full : A+B=univ) (D : Finset (Q × K))
    (safe : ∀ d ∈ D,d.1≠0) {j : Q} {x : K} (allow : (j,x) ∉ D) (h k : ℕ)
    (fib : (D.filter fun d => d.1=j).card ≤ h)
    (room : (2*D.card*(Fintype.card Kˣ*B.card)+h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k)
      ≤ Fintype.card Kˣ*Fintype.card K) :
    (forbiddenMoves full D j x).card*(2*k) ≤ Fintype.card (Kˣ × (Q → K)) := by
  classical
  let q := Fintype.card K
  let u := Fintype.card Kˣ
  let f := Fintype.card (Q → K)
  let ab := (A-A).card+(B-B).card
  let b := (forbiddenMoves full D j x).card
  let n := (D.filter fun d => d.1=j).card
  have total := forbidden_budget full D safe allow
  change b*q ≤ 2*D.card*(u*(B.card*f))+n*(ab*f)*q at total
  have substitute : b*q ≤ (2*D.card*(u*B.card)+h*ab*q)*f := by
    calc b*q ≤ _ := total
         _ = (2*D.card*(u*B.card)+n*ab*q)*f := by ring
         _ ≤ _ := Nat.mul_le_mul_right f (Nat.add_le_add_left
           (Nat.mul_le_mul_right q (Nat.mul_le_mul_right ab fib)) _)
  rw [Fintype.card_prod]
  have scaled : (b*(2*k))*q ≤ (u*f)*q := by
    calc (b*(2*k))*q = (b*q)*(2*k) := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ substitute
         _ = ((2*D.card*(u*B.card)+h*ab*q)*(2*k))*f := by ring
         _ ≤ _ := Nat.mul_le_mul_right f room
         _ = (u*f)*q := by ring
  exact Nat.le_of_mul_le_mul_right scaled (show 0 < q from Fintype.card_pos)

theorem finite_step {A B : Finset K} (full : A+B=univ) (Y : Finset Q)
    (D T Z : Finset (Q × K)) (two : ∀ v : Q,v+v=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (rows : ∀ z ∈ Z,z.1 ∈ Y) (allow : Disjoint Z D)
    (h k : ℕ) (kp : 0 < k) (fib : ∀ j ∈ Y,(D.filter fun d => d.1=j).card ≤ h)
    (room : (2*D.card*(Fintype.card Kˣ*B.card)+h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k)
      ≤ Fintype.card Kˣ*Fintype.card K)
    (ext : 2*D.card*T.card*(2*k) ≤ Fintype.card (Q × K)) :
    ∃ C : Finset (Q × K),T ⊆ C ∧ C.card ≤ T.card+(A.card+Y.card*B.card) ∧
      Disjoint (C+C) D ∧ (Z.filter fun z => z ∉ C+C).card*k ≤ Z.card := by
  apply contract_rows full Y D T Z two safe clean rows kp _ ext
  rintro ⟨j,x⟩ hz
  exact phase_capacity full D safe (disjoint_left.mp allow hz) h k (fib _ (rows _ hz)) room

end Green51SharedLines

#print axioms Green51SharedLines.phase_capacity
#print axioms Green51SharedLines.finite_step
