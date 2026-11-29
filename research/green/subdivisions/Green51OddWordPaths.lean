import Mathlib

/-! # Binary word bounds along an odd walk -/

namespace Green51OddWordPaths
open Finset
open scoped Classical
abbrev F := ZMod 2
variable {P I J : Type*} [AddCommGroup P] [Fintype I]

theorem shift (u v : I → F) (c:F) :
    hammingDist (fun i => c+u i) (fun i => c+v i)=hammingDist u v := by
  simp [hammingDist]

theorem one_errors (u v : I → F) :
    hammingDist u (fun i => 1+v i) = ((univ : Finset I).filter (fun i => u i=v i)).card := by
  have eq : ∀ a b:F, a≠1+b ↔ a=b := by decide
  simp [hammingDist,eq]

theorem walk_budget (b:ℕ) (word : P → I → F) (v : J → P)
    (one : ∀ x j,hammingDist (word (x+v j)) (fun i => 1+word x i) ≤ b)
    (S : Finset J) (x:P) :
    hammingDist (word (x+∑ j ∈ S,v j)) (fun i => (S.card:F)+word x i) ≤ S.card*b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hammingDist_self]
  | @insert j S fresh ih =>
    rw [sum_insert fresh,card_insert_of_notMem fresh]
    have step := one (x+∑ j ∈ S,v j) j
    have span := hammingDist_triangle (word (x+(v j+∑j∈S,v j))) (fun i => 1+word (x+∑j∈S,v j) i)
      (fun i => (((S.card+1:ℕ):F))+word x i)
    have eq1 : x+(v j+∑j∈S,v j)=(x+∑j∈S,v j)+v j := by abel
    rw [eq1] at span ⊢
    have eq2 : (fun i => (((S.card+1:ℕ):F))+word x i) =
        fun i => 1+((S.card:F)+word x i) := by funext i; push_cast; abel
    rw [eq2,shift] at span
    rw [eq2]
    simpa only [Nat.add_mul,one_mul,Nat.add_comm b] using span.trans (Nat.add_le_add step ih)
theorem walk (word : P → I → F) (v : J → P)
    (one : ∀ x j,hammingDist (word (x+v j)) (fun i => 1+word x i) ≤ 1)
    (S : Finset J) (x:P) :
    hammingDist (word (x+∑ j ∈ S,v j)) (fun i => (S.card:F)+word x i) ≤ S.card := by
  simpa using walk_budget 1 word v one S x
end Green51OddWordPaths

#print axioms Green51OddWordPaths.F
#print axioms Green51OddWordPaths.shift
#print axioms Green51OddWordPaths.one_errors
#print axioms Green51OddWordPaths.walk_budget
#print axioms Green51OddWordPaths.walk
