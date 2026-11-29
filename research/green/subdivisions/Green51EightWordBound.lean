import Mathlib

/-! # The binary Plotkin bound on eight words -/

namespace Green51OddWordPaths
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] [Fintype I]

theorem pairs (eight : Fintype.card X=8) (f : X → ZMod 2) :
    32 ≤ ∑ x:X, ∑ y:X, if f x=f y then (1:ℕ) else 0 := by
  classical
  let Z := (univ : Finset X).filter (fun x => f x=0)
  let O := (univ : Finset X).filter (fun x => f x ≠ 0)
  have total : Z.card+O.card = 8 := by
    simpa [Z,O,eight] using (card_filter_add_card_filter_not (s:=(univ:Finset X)) (fun x => f x=0))
  have e : ∀ a b:ZMod 2, a≠0 → (a=b ↔ b≠0) := by decide
  have row (x:X) : (∑ y:X,if f x=f y then (1:ℕ) else 0)=
      if f x=0 then Z.card else O.card := by
    by_cases z : f x=0
    · simp [Z,z,eq_comm]
    · rw [if_neg z]
      change (∑ y:X,if f x=f y then (1:ℕ) else 0)=O.card
      simp_rw [e _ _ z]
      rw [←sum_filter]
      simp [O]
  simp_rw [row]
  rw [sum_ite]
  simp only [sum_const]
  change 32 ≤ Z.card • Z.card + O.card • O.card
  change 32 ≤ Z.card * Z.card + O.card * O.card
  have bound : Z.card ≤ 8 := by omega
  have hO : O.card=8-Z.card := by omega
  rw [hO]
  interval_cases h : Z.card <;> decide

theorem plotkin (eight : Fintype.card X=8) (w:X → I → ZMod 2) (t:ℕ)
    (near : ∀ x y : X, x≠y → (univ.filter (fun i => w x i=w y i)).card ≤ t) :
    3*Fintype.card I ≤ 7*t := by
  classical
  let s (x y:X) := (univ.filter (fun i => w x i=w y i)).card
  have term (x y:X) : (∑ i,if w x i=w y i then (1:ℕ) else 0)=s x y := by simp [s]
  have low : (∑ _i:I,32) ≤ ∑ i:I, ∑ x:X, ∑ y:X, if w x i=w y i then (1:ℕ) else 0 :=
    sum_le_sum (fun i _ => pairs eight (fun x => w x i))
  have swap : (∑ i:I, ∑ x:X, ∑ y:X, if w x i=w y i then (1:ℕ) else 0)=∑ x:X,∑ y:X,s x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => term x y)
  have row (x:X) : (∑ y:X,s x y) ≤ Fintype.card I+7*t := by
    rw [←add_sum_erase _ _ (mem_univ x)]
    have off : (∑ y∈univ.erase x,s x y) ≤ ∑ _y∈(univ.erase x:Finset X),t :=
      sum_le_sum (fun y hy => near x y (Ne.symm (mem_erase.mp hy).1))
    have diag : s x x=Fintype.card I := by simp [s]
    rw [diag]
    simpa [card_erase_of_mem (mem_univ x),eight] using Nat.add_le_add_left off (Fintype.card I)
  have up : (∑x:X,∑y:X,s x y) ≤ ∑ _x:X,(Fintype.card I+7*t) := sum_le_sum (fun x _ => row x)
  rw [swap] at low
  have low' : Fintype.card I*32 ≤ ∑x:X,∑y:X,s x y := by simpa using low
  have up' : (∑x:X,∑y:X,s x y) ≤ 8*(Fintype.card I+7*t) := by simpa [eight] using up
  omega
end Green51OddWordPaths

#print axioms Green51OddWordPaths.pairs
#print axioms Green51OddWordPaths.plotkin
