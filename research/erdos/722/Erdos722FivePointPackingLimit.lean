import Erdos722OddPackingUniformLaw
import Erdos722CanonicalRegularProbability
import Erdos722FiveSpectrum

/-! For each prescribed Steiner system of critical odd block size the proportion of bijections
giving block-disjoint translates has an exact, group-independent limit. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv Filter Topology RegularPoisson HigherRegularPacking RegularPacking BlockRefinements
open scoped Classical
noncomputable section

theorem canonical_odd_regular_probability {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r+1) →
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
        |((packingLabellings D G).card:ℝ)/v.factorial-Real.exp (-(oddBoundary r/2))|<ε := by
  filter_upwards [uniform_odd_regular_success rank ep,eventually_ge_atTop r] with v prob fits
  intro D des G _ _ order
  let w : Fin v ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let B := transport w.toEmbedding D
  have db : B.IsBlockDesign r (2*r+1) := transport_equiv_design des w
  have thin (A) (a : A∈B) (C) (c : C∈B) (ne : A≠C) : (A∩C).card<r := by
    by_contra! cap
    exact ne (unique_carrier db cap a c inter_subset_left inter_subset_right)
  have count : (2*r+1).choose r*D.card=v.choose r := by
    simpa using IntegralDesign.flag_count des ∅ (by simp)
  have cov : coverage B r (2*r+1)=1 := by
    dsimp only [coverage,B]
    rw [card_transport,order]
    apply (div_eq_one_iff_eq (by exact_mod_cast (Nat.choose_pos fits).ne')).mpr
    exact_mod_cast (Nat.mul_comm ..).trans count
  have close := prob G order B db.1 thin
  rw [oddRate,cov,one_pow,one_mul,packingFraction,order] at close
  rwa [packing_labellings_card D w]

/-- Every sufficiently large order congruent to 1 or 5 modulo 20 supports a Steiner pair design.
For every such design and every group of that order the fraction of successful labellings
approaches exp(−3/20), uniformly in the design and the group. -/
theorem five_point_regular_packing_limit {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,(v%20=1 ∨ v%20=5) →
      (∃ D : Finset (Finset (Fin v)),D.IsBlockDesign 2 5) ∧
        ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign 2 5 →
          ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
            |((packingLabellings D G).card:ℝ)/v.factorial-Real.exp (-(3/20:ℝ))|<ε := by
  filter_upwards [eventually_ge_atTop 12801,canonical_odd_regular_probability (r:=2) (by decide) ep] with v large h
  intro residue
  refine ⟨Erdos722.Five.of_residues large residue,?_⟩
  have rate : oddBoundary 2/2=(3/20:ℝ) := by norm_num [oddBoundary,Nat.choose]
  simpa only [rate] using h

#print axioms canonical_odd_regular_probability
#print axioms five_point_regular_packing_limit
end
end Erdos722.OddRegularPoisson
