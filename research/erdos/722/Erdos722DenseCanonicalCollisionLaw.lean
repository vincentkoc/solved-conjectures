import Erdos722DenseLabellingTransport
import Erdos722CanonicalRegularProbability

/-! The dense collision law for any prescribed canonical block design and any
group of its order, with the statistic evaluated on the actual labellings. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv Filter Topology RegularPoisson HigherRegularPacking RegularPacking BlockRefinements
open scoped Classical
noncomputable section

theorem canonical_dense_frequency {r k : ℕ} (rank : 2≤r) (rk : r<k) (dense : k≤2*r)
    {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, ∀ D : Finset (Finset (Fin v)), D.IsBlockDesign r k →
      ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G=v →
        labellingException D G r k (fullRate r k) η < δ := by
  filter_upwards [uniform_dense_concentration rank rk dense ep dp,eventually_ge_atTop r] with v prob fits
  intro D des G _ _ order
  let w : Fin v≃G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let B := transport w.toEmbedding D
  have db : B.IsBlockDesign r k := transport_equiv_design des w
  have thin (A) (a : A∈B) (C) (c : C∈B) (ne : A≠C) : (A∩C).card<r := by
    by_contra! cap
    exact ne (unique_carrier db cap a c inter_subset_left inter_subset_right)
  have count : k.choose r*D.card=v.choose r := by simpa using IntegralDesign.flag_count des ∅ (by simp)
  have cov : coverage B r k=1 := by
    dsimp only [coverage,B]
    rw [card_transport,order]
    apply (div_eq_one_iff_eq (by exact_mod_cast (Nat.choose_pos fits).ne')).mpr
    exact_mod_cast (Nat.mul_comm ..).trans count
  have lim := prob G order B db.1 thin
  rw [designRate,cov,one_pow,one_mul] at lim
  rw [labelling_exception_eq D w (by omega : 0<k) db.1]
  exact lim

#print axioms canonical_dense_frequency
end
end Erdos722.DenseRegularCollisions
