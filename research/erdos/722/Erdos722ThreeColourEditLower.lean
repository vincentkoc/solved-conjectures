import Erdos722SeparateColourCharges
import Erdos722ThreeColourEditBudget

/-! # Sharp obstruction from three disjoint sets of charged blocks -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem separated_axes {W : RowSpace d} (zero : common W=⊥) (A : Fin 3 → AxisSpace d)
    (rep : rows (A 0) (A 1) (A 2)=W) (i : Fin 3) : axes W i=A i := by
  have sub := (rows_le_iff (A 0) (A 1) (A 2) W).mp rep.le
  have incl (j : Fin 3) : A j≤axes W j := by fin_cases j <;> first | exact sub.1 | exact sub.2.1 | exact sub.2.2
  have dis (j k : Fin 3) (ne : j≠k) : A j⊓A k=⊥ :=
    le_antisymm ((inf_le_inf (incl j) (incl k)).trans ((axes_pair W j k ne).trans zero).le) bot_le
  rw [←rep]
  fin_cases i
  · ext x
    change (x,0)∈rows _ _ _ ↔ _
    rw [first_directions,dis 1 2 (by decide),sup_bot_eq]
    rfl
  · ext x
    change (0,x)∈rows _ _ _ ↔ _
    rw [second_directions,dis 0 2 (by decide),sup_bot_eq]
    rfl
  · ext x
    change (x,x)∈rows _ _ _ ↔ _
    rw [diagonal_directions,dis 0 1 (by decide),sup_bot_eq]
    rfl

theorem separated_cost {I : Type*} [Fintype I] (t : I → TableTest d) (zero : common (testRows t)=⊥) :
    rowCost (testRows t)≤Fintype.card I := by
  classical
  let A := scalarSpace t
  have rep : rows (A 0) (A 1) (A 2)=testRows t := by
    apply annihilator_injective
    intro v
    rw [annihilates_rows,←pass_testRows,separated_tests t zero]
    exact ⟨fun ⟨a,b,c⟩ i => by fin_cases i <;> assumption,fun h => ⟨h 0,h 1,h 2⟩⟩
  have inj : Function.Injective primary := by decide +kernel
  have dis : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (charges t) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro b hi hj
    exact ne (inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  rw [rowCost,if_pos zero]
  calc
    _ ≤ ∑ i,(charges t i).card := by
      apply sum_le_sum
      intro i _
      rw [separated_axes zero A rep]
      exact scalar_budget_of_charge t i
    _ = (univ.biUnion (charges t)).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_univ _

theorem rowCost_lower (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (W : RowSpace d) (h : ∀ v,v∈survivors hd g b ↔ Annihilates v W) :
    rowCost W≤(changed (cosets g u) b).card := by
  by_cases zero : common W=⊥
  · obtain ⟨t,trace⟩ := extract_tests hd g u b (fun w => (h _).mpr (by simp [Annihilates,constants_zero]))
    have eq : W=testRows t := annihilator_injective fun v => (h v).symm.trans (trace v)
    rw [eq] at zero ⊢
    simpa only [Fintype.card_coe] using separated_cost t zero
  · have rank := rank_edit_bound hd g u b W h
    rw [rowCost,if_neg zero]
    omega

#print axioms separated_axes
#print axioms separated_cost
#print axioms rowCost_lower
end
end Erdos722.ThreeColourRows
