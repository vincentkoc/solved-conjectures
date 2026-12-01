import Erdos478SharpSignCeilings
import Erdos478ConditionedFibreAverages
import Mathlib.Data.Finset.Powerset

/-! Hamming weights of the fourteen sign coordinates have the exact binomial
law under uniform choice of sign vector. -/
namespace Erdos478.JacobiClasses
open Finset FrobeniusCounts ParityResolved
open scoped Classical
noncomputable section

def oddSet {I : Type*} [Fintype I] (s : I → ℤˣ) := univ.filter (fun i ↦ s i≠1)

def fromOddSet {I : Type*} (S : Finset I) (i : I) : ℤˣ := if i∈S then -1 else 1

def oddSetEquiv (I : Type*) [Fintype I] : (I → ℤˣ) ≃ Finset I where
  toFun := oddSet
  invFun := fromOddSet
  left_inv s := funext fun i ↦ by
    rcases Int.units_eq_one_or (s i) with h|h <;> simp [fromOddSet,oddSet,h]
  right_inv S := by ext i;simp [oddSet,fromOddSet]

theorem binomial_sign_weight (h : ℕ) :
    uniform (Fin 14 → ℤˣ) (fun s ↦ if oddCoordinates s=h then 1 else 0)=((14 : ℕ).choose h:ℝ)/16384 := by
  let f (S : Finset (Fin 14)) : ℝ := if S.card=h then 1 else 0
  have eq := uniform_equivalence (oddSetEquiv (Fin 14)) f
  change uniform (Fin 14 → ℤˣ) (fun s ↦ f (oddSetEquiv _ s))=_
  rw [eq]
  have layers : univ.filter (fun S : Finset (Fin 14) ↦ S.card=h)=univ.powersetCard h := by
    ext S
    simp
  have card : Fintype.card (Finset (Fin 14))=16384 := by
    rw [Fintype.card_finset,Fintype.card_fin]
    decide
  change (∑ S : Finset (Fin 14),if S.card=h then (1:ℝ) else 0)/_=_
  rw [sum_boole,layers,card_powersetCard,card_univ,Fintype.card_fin,card]
  norm_num

#print axioms oddSet
#print axioms fromOddSet
#print axioms oddSetEquiv
#print axioms binomial_sign_weight
end
end Erdos478.JacobiClasses
