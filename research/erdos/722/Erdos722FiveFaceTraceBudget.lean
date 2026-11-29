import Erdos722BinomialTraceAvoidance
import Erdos722FiveFacePartition

/-! The binomial avoidance cost depends on two exact multiplicities when
four points of one five-point block are marked. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical BigOperators
noncomputable section

theorem five_face_trace_cost {v : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v))
    (face : U.card=4) (s : ℕ) (single : ∀ R∈U.powersetCard 1,(traceFibre D U R).card=s) :
    binomialTraceCost D U 2 5=
      ((traceFibre D U ∅).card:ℝ)^2*binomialMatchCost (v-4) 5+
      4*(s:ℝ)^2*binomialMatchCost (v-4) 4 := by
  classical
  have layer (i : Fin 2) (b : ℕ) (rows : ∀ R∈U.powersetCard i.val,(traceFibre D U R).card=b) :
      (∑ R : U.powersetCard i.val,((traceFibre D U R.val).card:ℝ)^2*binomialMatchCost (v-U.card) (5-i.val))=
      (U.card.choose i.val:ℝ)*((b:ℝ)^2*binomialMatchCost (v-U.card) (5-i.val)) := by
    calc
      _=∑ _R : U.powersetCard i.val,(b:ℝ)^2*binomialMatchCost (v-U.card) (5-i.val) := by
        apply sum_congr rfl
        intro R _
        rw [rows R.val R.property]
      _=_ := by simp
  have zero : ∀ R∈U.powersetCard (0 : Fin 2).val,
      (traceFibre D U R).card=(traceFibre D U ∅).card := by
    intro R hr
    rw [card_eq_zero.mp (mem_powersetCard.mp hr).2]
  unfold binomialTraceCost
  rw [Fintype.sum_sigma,Fin.sum_univ_two,layer 0 _ zero,layer 1 _ single]
  simp [face,mul_assoc]

#print axioms five_face_trace_cost
end
end Erdos722.CyclicPacking
