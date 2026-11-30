import Erdos722DenseCanonicalCollisionLaw
import Erdos722OddDisjointFailure

/-! In the dense regime the fraction of labellings giving block-disjoint
regular translates tends to zero, uniformly over designs and groups. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv Filter Topology OddRegularPoisson RegularPoisson HigherRegularPacking RegularPacking BlockRefinements
open scoped Classical
noncomputable section

theorem dense_regular_packing_rare {r k : ℕ} (rank : 2≤r) (rk : r<k) (dense : k≤2*r)
    {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, ∀ D : Finset (Finset (Fin v)), D.IsBlockDesign r k →
      ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G=v →
        ((packingLabellings D G).card:ℝ)/v.factorial < δ := by
  have pos : 0<fullRate r k := by unfold fullRate; positivity
  filter_upwards [canonical_dense_frequency rank rk dense pos dp] with v prob
  intro D des G _ _ order
  let w : Fin v≃G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let B := transport w.toEmbedding D
  have db : B.IsBlockDesign r k := transport_equiv_design des w
  have thin (A) (a : A∈B) (C) (c : C∈B) (ne : A≠C) : (A∩C).card<r := by
    by_contra! cap
    exact ne (unique_carrier db cap a c inter_subset_left inter_subset_right)
  have small := (odd_success_zero_counts B db.1 thin).1
  have inc : markedZero B k ⊆ univ.filter (fun g : Perm G =>
      fullRate r k≤|scaledCount B r k g-fullRate r k|) := by
    intro g hg
    have zero : markedCount (orientedSources B) (regularPairTargets G k) g=0 := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _,by simp [scaledCount,zero,abs_of_pos pos]⟩
  have lim := prob D des G order
  rw [labelling_exception_eq D w (by omega : 0<k) db.1] at lim
  rw [packing_labellings_card D w]
  apply lt_of_le_of_lt _ lim
  unfold exceptionalFraction
  rw [Fintype.card_perm,order]
  exact div_le_div_of_nonneg_right (by exact_mod_cast small.trans (card_le_card inc)) (by positivity)

#print axioms dense_regular_packing_rare
end
end Erdos722.DenseRegularCollisions
