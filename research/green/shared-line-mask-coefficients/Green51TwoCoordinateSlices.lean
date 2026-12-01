import Green51MeanUncoveredDirections

/-! # Counting events on two coordinates of a uniform function -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51SharedLines

theorem translated_count {P : Type*} [AddCommGroup P] [DecidableEq P] [Fintype P]
    (B : Finset P) (g : P) : (univ.filter fun p : P => p+g ∈ B).card=B.card := by
  classical
  rw [card_filter]
  calc _ = ∑ p : P,ite (p ∈ B) 1 0 :=
         Equiv.sum_comp (Equiv.addRight g) (fun p : P => ite (p ∈ B) (1 : ℕ) 0)
       _ = _ := by simp

theorem shift_budget {P K : Type*} [AddCommGroup P] [DecidableEq P] [Fintype P] [Fintype K]
    (B : Finset P) (move : K → P) (b : ℕ)
    (cap : ∀ p : P,(univ.filter fun k : K => p+move k ∈ B).card ≤ b) :
    B.card*Fintype.card K ≤ b*Fintype.card P := by
  classical
  calc _ = ∑ k : K,(univ.filter fun p : P => p+move k ∈ B).card := by
              simp_rw [translated_count]
              simp [Nat.mul_comm]
       _ = ∑ p : P,(univ.filter fun k : K => p+move k ∈ B).card := by
              simp only [card_filter]
              rw [sum_comm]
       _ ≤ ∑ _p : P,b := sum_le_sum fun p _ => cap p
       _ = _ := by simp [Nat.mul_comm]

theorem coordinate_budget {I K : Type*} [DecidableEq I] [Fintype I]
    [AddCommGroup K] [DecidableEq K] [Fintype K]
    {i j : I} (ne : i≠j) (events : K → Finset K) (b : ℕ) (cap : ∀ x,(events x).card ≤ b) :
    (univ.filter fun u : I → K => u j ∈ events (u i)).card*Fintype.card K
      ≤ b*Fintype.card (I → K) := by
  classical
  apply shift_budget _ (fun k => Pi.single j k)
  intro u
  let C := events (u i)
  have eq : (univ.filter fun k : K =>
      u+Pi.single j k ∈ (univ.filter fun v : I → K => v j ∈ events (v i)))=
      (univ.filter fun k : K => k+u j ∈ C) := by
    ext k
    simp [C,Pi.single_eq_of_ne ne,add_comm]
  rw [eq,translated_count]
  exact cap _

end Green51SharedLines

#print axioms Green51SharedLines.translated_count
#print axioms Green51SharedLines.shift_budget
#print axioms Green51SharedLines.coordinate_budget
