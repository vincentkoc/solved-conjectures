import Green51BinarySyndromeColumns

/-! # Binary edge words and their odd-degree boundary -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped symmDiff
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

inductive Reaches (Q : V → V → Word n) : Finset V → Word n → ℕ → Prop
  | nil : Reaches Q ∅ 0 0
  | edge (i j : V) (different : i≠j) : Reaches Q {i,j} (Q i j) 1
  | combine {A B : Finset V} {u v : Word n} {k l : ℕ} :
      Reaches Q A u k → Reaches Q B v l → Reaches Q (A ∆ B) (u+v) (k+l)
  | weaken {A : Finset V} {u : Word n} {k l : ℕ} :
      Reaches Q A u k → k≤ l → Reaches Q A u l

theorem zero_word (Q : V → V → Word n) : Reaches Q ∅ 0 0 := .nil

theorem union_word {Q : V → V → Word n} {A B : Finset V} {u v : Word n} {k l : ℕ}
    (a : Reaches Q A u k) (b : Reaches Q B v l) (dis : Disjoint A B) :
    Reaches Q (A∪B) (u+v) (k+l) := by
  have eq : A ∆ B = A∪B := by
    ext i
    by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp_all [mem_symmDiff,Finset.disjoint_left]
  exact eq ▸ a.combine b

def Dominates (Q : V → V → Word n) : Prop :=
  ∀ Y q k,Reaches Q Y q k → Y.card≤ k+weight q

end Green51BoundaryRank

#print axioms Green51BoundaryRank.zero_word
#print axioms Green51BoundaryRank.union_word
