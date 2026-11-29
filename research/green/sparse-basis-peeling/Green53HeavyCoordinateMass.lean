import Green53PeelingIncidences
import Green53SparseIncidenceOrientation

/-! # Separating inputs of high total incidence -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

noncomputable def heavy (S : E → Finset J) (D : ℕ) := univ.filter fun j => D < (incidents S j).card

theorem heavy_mass (S : E → Finset J) (B D : ℕ) (width : ∀ e, (S e).card ≤ B) :
    (D+1)*(heavy S D).card ≤ B*Fintype.card E := by
  classical
  have swap : (∑ j,(incidents S j).card)= ∑ e, (S e).card := by
    simp only [incidents,card_filter]
    rw [sum_comm]
    simp
  calc
    _ = ∑ _j∈heavy S D,(D+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ j∈heavy S D,(incidents S j).card := sum_le_sum fun j hj => (mem_filter.mp hj).2
    _ ≤ ∑ j,(incidents S j).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ e,(S e).card := swap
    _ ≤ ∑ _e:E,B := sum_le_sum fun e _ => width e
    _ = _ := by simp [Nat.mul_comm]

noncomputable def residualRows (S : E → Finset J) (H : Finset J) := univ.filter fun e => ¬S e ⊆ H
noncomputable def residualSupport (S : E → Finset J) (H : Finset J) (e : residualRows S H) := S e.val \ H

theorem residual_nonempty (S : E → Finset J) (H : Finset J) (e : residualRows S H) :
    (residualSupport S H e).Nonempty := by
  classical
  obtain ⟨x,hx,away⟩ := Finset.not_subset.mp (mem_filter.mp e.property).2
  exact ⟨x,mem_sdiff.mpr ⟨hx,away⟩⟩

theorem residual_degree (S : E → Finset J) (D : ℕ) (j : J) :
    (incidents (residualSupport S (heavy S D)) j).card ≤ D := by
  classical
  by_cases hj:j∈heavy S D
  · have none : incidents (residualSupport S (heavy S D)) j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact (mem_sdiff.mp (mem_filter.mp he).2).2 hj
    simp [none]
  · have low : (incidents S j).card ≤ D := Nat.le_of_not_gt fun hi => hj (mem_filter.mpr ⟨mem_univ _,hi⟩)
    apply le_trans _ low
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp he).2).1⟩
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.heavy
#print axioms Green53HeavyBasisWindows.heavy_mass
#print axioms Green53HeavyBasisWindows.residualRows
#print axioms Green53HeavyBasisWindows.residualSupport
#print axioms Green53HeavyBasisWindows.residual_nonempty
#print axioms Green53HeavyBasisWindows.residual_degree
