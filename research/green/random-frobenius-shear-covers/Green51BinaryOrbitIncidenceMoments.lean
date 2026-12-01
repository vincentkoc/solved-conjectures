import Green51FrobeniusPairwiseIncidences

/-! # sums of surviving multiplicative orbit entries and their ordered pairs -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

variable {X A : Type*} [Fintype A]

noncomputable def survivors (D : Finset X) (C : X → Finset A) (a : A) : ℕ :=
  (D.filter (fun x => a∈C x)).card

theorem first_sum (D : Finset X) (C : X → Finset A) :
    ∑ a,survivors D C a=∑ x∈D,(C x).card := by
  classical
  simp only [survivors,card_filter]
  rw [sum_comm]
  simp

theorem square_sum (D : Finset X) (C : X → Finset A) :
    ∑ a,(survivors D C a)^2=∑ x∈D,∑ y∈D,((C x)∩(C y)).card := by
  classical
  let ind (a : A) (x : X) := if a∈C x then 1 else (0:ℕ)
  have counts (a : A) : survivors D C a=∑ x∈D,ind a x := card_filter ..
  simp_rw [counts,pow_two,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have term (a : A) : ind a x*ind a y=if a∈C x∩C y then 1 else 0 := by
    by_cases hx : a∈C x <;> by_cases hy : a∈C y <;> simp [ind,hx,hy]
  simp_rw [term]
  simp
  congr 1
  ext b
  simp

theorem diagonal_terms (D : Finset X) (a b : ℚ) :
    ∑ x∈D,∑ y∈D,(if x=y then a else b)=(D.card:ℚ)*a+(D.card:ℚ)*((D.card:ℚ)-1)*b := by
  classical
  have row (x : X) (hx : x∈D) : ∑ y∈D,(if x=y then a else b)=a+(D.card-1:ℕ)*b := by
    rw [←Finset.add_sum_erase D _ hx,if_pos rfl]
    congr 1
    rw [←card_erase_of_mem hx]
    calc _=∑ _∈D.erase x,b := by
           apply sum_congr rfl
           intro y hy
           rw [if_neg (mem_erase.mp hy).1.symm]
         _=_ := by simp
  by_cases empty : D=∅
  · simp [empty]
  · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    calc _ = ∑ _∈D,(a+(D.card-1:ℕ)*b) := sum_congr rfl row
         _ = _ := by simp [Nat.cast_sub (by omega : 1 ≤ D.card)];ring

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.first_sum
#print axioms Green51RandomFrobeniusShears.square_sum
#print axioms Green51RandomFrobeniusShears.diagonal_terms
