import Erdos722DenseVarianceEnvelope

/-! Uniform concentration of disjoint translated block-pair counts for every
partial Steiner family on every group, throughout the region `r < k ≤ 2*r`. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

def exceptionalFraction {I : Type*} [Fintype I] (f : I → ℝ) (c η : ℝ) :=
  (((univ.filter fun i : I => η≤|f i-c|).card:ℝ)/(Fintype.card I:ℝ))

theorem transfer_tail {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    {c η : ℝ} (ep : 0<η) (close : |finiteMean f-c|<η/2) :
    (η/2)^2*exceptionalFraction f c η ≤ finiteMean (fun i => (f i-finiteMean f)^2) := by
  have inc : (univ.filter fun i : I => η≤|f i-c|) ⊆
      univ.filter fun i : I => η/2≤|f i-finiteMean f| := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have bad := (mem_filter.mp hi).2
    have tri := abs_sub_le (f i) (finiteMean f) c
    linarith
  have prop : exceptionalFraction f c η ≤ exceptionalFraction f (finiteMean f) (η/2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inc) (by positivity)
  exact (mul_le_mul_of_nonneg_left prop (sq_nonneg _)).trans
    (tail_from_deviations f (finiteMean f) (half_pos ep))

theorem uniform_dense_concentration {r k : ℕ} (rank : 2≤r) (rk : r<k) (dense : k≤2*r)
    {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], Fintype.card G=v →
      ∀ D : Finset (Finset G), (∀ A∈D, A.card=k) →
      (∀ A∈D, ∀ B∈D, A≠B → (A∩B).card<r) →
      exceptionalFraction (scaledCount D r k) (designRate D r k) η < δ := by
  have hμ := (tendsto_order.mp (mean_envelope_zero rk.le (by omega) dense)).2 (η/2) (half_pos ep)
  have hσ := (tendsto_order.mp (variance_envelope_zero rk.le (by omega) dense)).2 ((η/2)^2*δ)
    (mul_pos (sq_pos_of_pos (half_pos ep)) dp)
  filter_upwards [hμ,hσ,eventually_ge_atTop (8*k)] with v m s room
  intro G _ _ _ order D uniform thin
  subst v
  have close := (mean_proximity (by omega : 0<r) rk.le D uniform thin (by omega)).trans_lt m
  have tail := (transfer_tail (scaledCount D r k) ep close).trans
    (common_variance_bound (by omega) rk.le dense D uniform thin room)
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos (half_pos ep))).mp (tail.trans_lt s)

#print axioms exceptionalFraction
#print axioms transfer_tail
#print axioms uniform_dense_concentration
end
end Erdos722.DenseRegularCollisions
