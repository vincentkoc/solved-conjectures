import Green19AllDirectionCollisions
import FormalConjectures.GreensOpenProblems.«19»

/-! Change between the corners of the canonical host and the tripartite coordinates.
The zero difference contributes exactly the number of occupied cells. -/

open Finset Green19TripartiteHoleClosure Green19FiniteWedgeCounts Green19AllDirectionCollisions

namespace Green19AggregateCornerCount

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def hole (A : Finset (G × G)) (x y : G) : Prop := (x,y)∉A

noncomputable def count (A : Finset (G × G)) : ℤ :=
  ∑ d ∈ (univ.erase (0:G)), ((Green19.S d A).card:ℤ)

theorem sum_bit {X : Type*} [Fintype X] (s : Finset X) :
    (∑ x,bit (x∈s))=(s.card:ℤ) := by
  classical
  calc _ = ∑ x : X, (if x∈s then (1:ℤ) else 0) := by
             apply sum_congr rfl
             intro x _
             by_cases h : x∈s <;> simp [h,bit]
       _ = _ := by simpa using (Finset.sum_boole (R:=ℤ) (fun x : X => x∈s) univ)

omit [DecidableEq G] in
theorem at_direction (A : Finset (G × G)) (d : G) :
    (∑ x,∑ y,bit (Green19.IsCorner A x y d))=((Green19.S d A).card:ℤ) := by
  classical
  rw [← sum_bit, Fintype.sum_prod_type]
  simp [Green19.S]

omit [DecidableEq G] in
theorem all_directions (A : Finset (G × G)) : allCorners (hole A)=
    ∑ d, ((Green19.S d A).card:ℤ) := by
  classical
  unfold allCorners triple
  calc _ = ∑ x, ∑ y, ∑ d, bit (Green19.IsCorner A x y d) := by
             apply sum_congr rfl
             intro x _
             apply sum_congr rfl
             intro y _
             refine Fintype.sum_equiv (Equiv.subRight (x+y)) _ _ (fun z => ?_)
             simp only [rowEdge,colEdge,hole,Green19.IsCorner,not_not,Equiv.subRight_apply]
             rw [show x+(z-(x+y))=z-y by abel,show y+(z-(x+y))=z-x by abel]
             simp only [and_comm]
       _ = ∑ d, ∑ x, ∑ y, bit (Green19.IsCorner A x y d) := by
             conv_lhs => arg 2; intro x; rw [sum_comm]
             rw [sum_comm]
       _ = _ := by simp only [at_direction]

theorem zero_direction (A : Finset (G × G)) : Green19.S (0:G) A=A := by
  ext p
  simp [Green19.S,Green19.IsCorner]

theorem nonzero_directions (A : Finset (G × G)) : allCorners (hole A)=count A+A.card := by
  rw [all_directions,← sum_erase_add _ _ (mem_univ (0:G)),zero_direction]
  rfl

omit [AddCommGroup G] in
theorem size_holes (A : Finset (G × G)) : size (hole A)=(Fintype.card G:ℤ)^2-A.card := by
  classical
  change (∑ x,∑ y,bit ((x,y)∉A))=_
  have c := sum_bit Aᶜ
  rw [Fintype.sum_prod_type] at c
  simp only [Finset.mem_compl] at c
  rw [c,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ A),Fintype.card_prod,Nat.cast_mul,sq]

end Green19AggregateCornerCount
