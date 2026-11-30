import Green51CayleyRectangleMass

/-! # Averaging labelings after replacing the endpoints of one edge -/

open scoped Pointwise

open Finset
namespace Green51PoissonPatternCounts
open scoped Classical
variable {I X : Type*} [DecidableEq I]

def put (f : I→X) (i j : I) (x y : X) : I→X :=
  fun k => if k=j then y else if k=i then x else f k

theorem put_left (f : I→X) {i j : I} (ne : i≠j) (x y : X) : put f i j x y i=x := by
  simp [put,ne]

theorem put_right (f : I→X) (i j : I) (x y : X) : put f i j x y j=y := by
  simp [put]

theorem put_away (f : I→X) {i j k : I} (hi : k≠i) (hj : k≠j) (x y : X) :
    put f i j x y k=f k := by simp [put,hi,hj]

theorem restore (f : I→X) (i j : I) (x y : X) :
    put (put f i j x y) i j (f i) (f j)=f := by
  funext k
  by_cases hj : k=j
  · subst k;simp [put]
  · by_cases hi : k=i
    · subst k;simp [put,hj]
    · simp [put,hi,hj]

def swap_slots (i j : I) (ne : i≠j) : ((I→X) × (X×X)) ≃ ((I→X) × (X×X)) where
  toFun p := (put p.1 i j p.2.1 p.2.2,p.1 i,p.1 j)
  invFun p := (put p.1 i j p.2.1 p.2.2,p.1 i,p.1 j)
  left_inv := by rintro ⟨f,x,y⟩;simp [restore,put_left _ ne,put_right]
  right_inv := by rintro ⟨f,x,y⟩;simp [restore,put_left _ ne,put_right]

theorem average_replacement [Fintype I] [Fintype X] (i j : I) (ne : i≠j) (g : (I→X)→ℝ) :
    (∑ f : I→X,∑ x : X,∑ y : X,g (put f i j x y))=(Fintype.card X:ℝ)^2*(∑ f,g f) := by
  classical
  have perm := (swap_slots (X:=X) i j ne).sum_comp (fun p => g p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at perm
  have eq : (∑ f : I→X, ∑ v : X×X,g (put f i j v.1 v.2))=
      ∑ f : I→X, ∑ _v : X×X,g f := perm
  simpa [Fintype.sum_prod_type,Finset.mul_sum,pow_two,mul_assoc] using eq

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.put
#print axioms Green51PoissonPatternCounts.put_left
#print axioms Green51PoissonPatternCounts.put_right
#print axioms Green51PoissonPatternCounts.put_away
#print axioms Green51PoissonPatternCounts.restore
#print axioms Green51PoissonPatternCounts.swap_slots
#print axioms Green51PoissonPatternCounts.average_replacement
