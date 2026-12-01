import Green51TwoCoordinateSlices
import Green51LineFibreObstructions

/-! # Counting incidence events for random offsets on parallel lines -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51SharedLines

theorem sum_fibres {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (E : S → Finset T) :
    (univ.filter fun p : S × T => p.2 ∈ E p.1).card = ∑ s : S,(E s).card := by
  classical
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp

theorem uniform_coordinate {I K S : Type*} [DecidableEq I] [Fintype I] [AddCommGroup K]
    [DecidableEq K] [Fintype K] [Fintype S] {i j : I} (ne : i≠j)
    (E : S → K → Finset K) (b : ℕ) (cap : ∀ s x,(E s x).card ≤ b) :
    (univ.filter fun p : S × (I → K) => p.2 j ∈ E p.1 (p.2 i)).card*Fintype.card K ≤
      Fintype.card S*(b*Fintype.card (I → K)) := by
  classical
  let row (s : S) := univ.filter fun u : I → K => u j ∈ E s (u i)
  have eq : (univ.filter fun p : S × (I → K) => p.2 j ∈ E p.1 (p.2 i)) =
      (univ.filter fun p : S × (I → K) => p.2 ∈ row p.1) := by ext p;simp [row]
  rw [eq,sum_fibres,sum_mul]
  calc _ ≤ ∑ _s : S,b*Fintype.card (I → K) := sum_le_sum fun s _ => coordinate_budget ne _ _ (cap s)
       _ = _ := by simp

theorem scalar_slices {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    (R : Finset S) :
    (univ.filter fun p : S × T => p.1 ∈ R).card=R.card*Fintype.card T := by
  classical
  have eq : (univ.filter fun p : S × T => p.1 ∈ R)=R ×ˢ univ := by ext p;simp
  rw [eq,card_product,card_univ]

theorem union_budget {M J : Type*} [DecidableEq M] (D : Finset J) (E : J → Finset M)
    (w b : ℕ) (cap : ∀ j ∈ D,(E j).card*w ≤ b) :
    (D.biUnion E).card*w ≤ D.card*b := by
  classical
  calc _ ≤ (∑ j ∈ D,(E j).card)*w := Nat.mul_le_mul_right w card_biUnion_le
       _ = ∑ j ∈ D,(E j).card*w := sum_mul _ _ _
       _ ≤ ∑ _j ∈ D,b := sum_le_sum cap
       _ = _ := by simp

end Green51SharedLines

#print axioms Green51SharedLines.sum_fibres
#print axioms Green51SharedLines.uniform_coordinate
#print axioms Green51SharedLines.scalar_slices
#print axioms Green51SharedLines.union_budget
