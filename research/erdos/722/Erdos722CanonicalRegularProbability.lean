import Erdos722RegularLabellingCensus
import Erdos722SignedSteinerObstruction

/-! The exact critical probability for all labellings of every canonical prescribed Steiner system. -/
namespace Erdos722.RegularPoisson
open Finset Equiv RegularPacking BlockRefinements HigherRegularPacking Filter Topology
open scoped Classical
noncomputable section

theorem canonical_regular_probability {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r+2) →
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
        |((packingLabellings D G).card:ℝ)/v.factorial-Real.exp (-(involutionDensity G*evenBoundary r))|<ε := by
  filter_upwards [uniform_regular_success rank ep,eventually_ge_atTop r] with v h fits
  intro D des G _ _ order
  let w : Fin v ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let T := transport w.toEmbedding D
  have du : T.IsBlockDesign r (2*r+2) := transport_equiv_design des w
  have thin (A) (a : A∈T) (B) (b : B∈T) (ne : A≠B) : (A∩B).card<r := by
    by_contra! meet
    exact ne (unique_carrier du meet a b inter_subset_left inter_subset_right)
  have count : (2*r+2).choose r*D.card=v.choose r := by
    simpa using IntegralDesign.flag_count des ∅ (by simp)
  have rate : expectedRate T r=involutionDensity G*evenBoundary r := by
    have cov : coverage T r (2*r+2)=1 := by
      dsimp only [coverage,T]
      rw [card_transport,order]
      apply (div_eq_one_iff_eq (by exact_mod_cast (Nat.choose_pos fits).ne')).mpr
      exact_mod_cast (Nat.mul_comm ..).trans count
    simp [expectedRate,cov]
  have close := h G order T du.1 thin
  rw [rate] at close
  rw [packingFraction,order] at close
  rw [packing_labellings_card D w]
  exact close

#print axioms canonical_regular_probability
end
end Erdos722.RegularPoisson
