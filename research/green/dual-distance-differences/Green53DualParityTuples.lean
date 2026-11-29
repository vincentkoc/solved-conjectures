import Green53WalshFiniteCharacters
import Mathlib

/-! # Short parity relations in repeated lists of readings -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts
open scoped Classical
variable {J P : Type*} [Fintype J] [Fintype P] [DecidableEq P]

def ShortIndependent (r:P→V J) (d:ℕ) : Prop :=
  ∀ c:V P,(univ.filter (fun p=>c p≠0)).card≤d → (∑ p,c p • r p)=0 → c=0

noncomputable def coefficients {d:ℕ} (v:Fin d→P) : V P := ∑ i,Pi.single (v i) 1

theorem coefficient_support {d:ℕ} (v:Fin d→P) :
    (univ.filter (fun p=>coefficients v p≠0)).card≤d := by
  classical
  have sub : univ.filter (fun p=>coefficients v p≠0)⊆univ.image v := by
    intro p hp
    by_contra h
    have off (i:Fin d) : v i≠p := by intro eq; exact h (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    exact (mem_filter.mp hp).2 (by simp [coefficients,Finset.sum_apply,Pi.single_apply,off])
  exact (card_le_card sub).trans (by simpa using card_image_le (s:=univ) (f:=v))

theorem combine {d:ℕ} (r:P→V J) (v:Fin d→P) :
    (∑ p,coefficients v p • r p)=∑ i,r (v i) := by
  classical
  simp only [coefficients,Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Pi.single_apply,ite_smul]

theorem tuple_test {d k:ℕ} (r:P→V J) (v:Fin d→P) (dk:d≤k) (ind:ShortIndependent r k) :
    (∑ i,r (v i))=0 ↔ coefficients v=0 := by
  rw [←combine r v]
  constructor
  · exact ind _ ((coefficient_support v).trans dk)
  · intro eq
    simp [eq]

theorem averaged_character {L:Type*} [Fintype L] (r:L→V J) :
    (∑ x:V J,∏ i,character (r i) x)/(2:ℂ)^Fintype.card J =
      if (∑ i,r i)=0 then 1 else 0 := by
  classical
  have prodEq (x:V J) (T:Finset L) : ∏ i∈T,character (r i) x=character (∑ i∈T,r i) x := by
    induction T using Finset.induction_on with
    | empty => simp [character_zero]
    | insert a T off ih => rw [prod_insert off,sum_insert off,character_add,ih]
  simp_rw [prodEq]
  rw [sum_character]
  split_ifs <;> simp

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.ShortIndependent
#print axioms Green53DualDistancePairs.coefficients
#print axioms Green53DualDistancePairs.coefficient_support
#print axioms Green53DualDistancePairs.combine
#print axioms Green53DualDistancePairs.tuple_test
#print axioms Green53DualDistancePairs.averaged_character
