import Erdos722BinomialTraceAvoidance
import Erdos722HalfStepMatches
import Erdos722CyclicCopies

/-! A single cyclic labelling for all nonzero shifts from the total cost of
half of their differences and the exact trace-fibre sizes. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

theorem half_step_labelling {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (tk : t≤k) (U : Finset (Fin v)) (positive : 0<v-U.card) (room : 2*k≤v-U.card)
    (good : ∀ d : ZMod (v-U.card),d≠0 → GoodShift D U t d)
    (budget : ((v-U.card)/2:ℕ)*binomialTraceCost D U t k<1) :
    ∃ e : FreePoints U ≃ ZMod (v-U.card),Safe D U t e := by
  classical
  let N := v-U.card
  let : NeZero N := ⟨positive.ne'⟩
  let e : FreePoints U ≃ ZMod N := Fintype.equivOfCardEq (by simp [N])
  have usable (i : Fin (N/2)) := good (halfStep i) (halfStep_ne_zero i)
  obtain ⟨g,avoid⟩ := external_binomial_avoidance design tk U
    (fun i : Fin (N/2) => turn e (halfStep i)) (fun i => turn_long _ _ (usable i).1) (by
      intro i A hA out f hit
      have dv := order_dvd_invariant_card e (halfStep i) ((freeBlock U A).map f.toEmbedding) hit
      rw [card_map] at dv
      exact (usable i).2 A hA out dv) room (by simpa only [Fintype.card_fin] using budget)
  refine ⟨g.trans e,?_⟩
  intro d hd A hA B hB out tr hit
  have ne : d≠0 := by
    rintro rfl
    exact hd.2 A hA out (by simp)
  obtain ⟨i,pos|neg⟩ := halfStep_or_neg ne
  · exact avoid i A hA B hB out tr ((turn_label_match_iff e g _ _ _).mp (pos.symm ▸ hit))
  · have outB : ¬B⊆U := by
      intro sub
      apply out
      apply inter_eq_left.mp
      apply eq_of_subset_of_card_le inter_subset_left
      rw [tr,inter_eq_left.mpr sub,design.1 _ hA,design.1 _ hB]
    have rev := reverse_turn_match (g.trans e) d hit
    exact avoid i B hB A hA outB tr.symm ((turn_label_match_iff e g _ _ _).mp (neg.symm ▸ rev))

#print axioms half_step_labelling
end
end Erdos722.CyclicPacking
