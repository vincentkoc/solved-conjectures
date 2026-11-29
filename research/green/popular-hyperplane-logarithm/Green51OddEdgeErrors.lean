import Green51OddCircuitBasis
import Green51ShellEditReserve

/-! # Errors along an odd zero-sum walk in a binary Cayley graph -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51PopularLayers
open scoped Classical Pointwise
namespace Green51PopularHyperplanes

def bit {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : F := if x ∈ A then 1 else 0

def errors {n : ℕ} (A : Finset (Cube n)) (d : Cube n) (u : F) : Finset (Cube n) :=
  univ.filter fun x => bit A x + bit A (x+d) ≠ u

theorem errors_triangle {n : ℕ} (A : Finset (Cube n)) (d e : Cube n) (u v : F) :
    (errors A (d+e) (u+v)).card ≤ (errors A d u).card+(errors A e v).card := by
  let shift := Equiv.addRight d
  have sub : errors A (d+e) (u+v) ⊆ (errors A d u) ∪ (errors A e v).map shift.symm.toEmbedding := by
    intro x hx
    have bad := (mem_filter.mp hx).2
    by_cases h : x ∈ errors A d u
    · exact mem_union_left _ h
    · apply mem_union_right
      apply mem_map.mpr
      refine ⟨x+d,?_,shift.symm_apply_apply x⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun same => ?_⟩
      have hd : bit A x+bit A (x+d)=u := by simpa [errors] using h
      apply bad
      rw [← hd,←same,← add_assoc x d e]
      have twice := ZModModule.add_self (G:=F) (bit A (x+d))
      linear_combination -twice
  exact (card_le_card sub).trans ((card_union_le _ _).trans_eq (by rw [card_map]))

theorem errors_sum {n : ℕ} (A D : Finset (Cube n)) :
    (errors A (∑ d ∈ D,d) (D.card : F)).card ≤ ∑ d ∈ D,(errors A d 1).card := by
  induction D using Finset.induction_on with
  | empty =>
    have no : errors A 0 0 = ∅ := by
      ext x; simp [errors,ZModModule.add_self (G:=F)]
    simp [no]
  | insert d D hd ih =>
    simp only [sum_insert hd,card_insert_of_notMem hd,Nat.cast_add,Nat.cast_one]
    rw [add_comm (D.card:F)]
    exact (errors_triangle A d _ 1 _).trans (Nat.add_le_add_left ih _)

theorem odd_walk {n : ℕ} (A D : Finset (Cube n)) (odd : Odd D.card) (loop : ∑ d ∈ D, d = 0) :
    2^n ≤ ∑ d ∈ D,(errors A d 1).card := by
  have all : errors A 0 1 = univ := by ext x; simp [errors,ZModModule.add_self (G:=F)]
  simpa [loop,odd.natCast_zmod_two,all,Green50Downsets.Cube] using errors_sum A D

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.bit
#print axioms Green51PopularHyperplanes.errors
#print axioms Green51PopularHyperplanes.errors_triangle
#print axioms Green51PopularHyperplanes.errors_sum
#print axioms Green51PopularHyperplanes.odd_walk
