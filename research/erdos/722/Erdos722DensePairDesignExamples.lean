import Erdos722DenseRegularPackingRarity
import Erdos722HananiFour
import Erdos722QuadrupleSpectrum
import Erdos722DerivedAffine

/-! Exact admissibility for three small block designs with different powers
of the order in the collision law. Existence uses Hanani's spectra and
derivation of a triple system from a quadruple system. -/

namespace Erdos722.DenseRegularCollisions
open Finset Filter Topology RegularPoisson
open scoped Classical
noncomputable section
universe u

def admissibleProfile (v r k m : ℕ) (c η δ : ℝ) : Prop :=
  (∃ D : Finset (Finset (Fin v)), D.IsBlockDesign r k) ∧
    ∀ D : Finset (Finset (Fin v)), D.IsBlockDesign r k →
      ∀ (G : Type u) [Group G] [Fintype G], Fintype.card G=v →
        (((univ.filter fun e : Fin v≃G => η≤|(labelledCollisionCount D k e:ℝ)/(v:ℝ)^m-c|).card:ℝ)/
          v.factorial < δ) ∧ ((packingLabellings D G).card:ℝ)/v.factorial < δ

theorem profiles_of_existence {r k : ℕ} (rank : 2≤r) (rk : r<k) (dense : k≤2*r)
    {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, (∃ D : Finset (Finset (Fin v)), D.IsBlockDesign r k) →
      admissibleProfile.{u} v r k (denseDegree r k) (fullRate r k) η δ := by
  filter_upwards [canonical_dense_frequency.{u} rank rk dense ep dp,
    dense_regular_packing_rare.{u} rank rk dense dp] with v count rare
  intro existsD
  refine ⟨existsD, ?_⟩
  intro D des G _ _ order
  have c := count D des G order
  unfold labellingException at c
  rw [order] at c
  exact ⟨c,rare D des G order⟩

theorem triple_system_collisions {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, (v%6=1 ∨ v%6=3) →
      admissibleProfile.{u} v 2 3 2 (1/12) η δ := by
  filter_upwards [profiles_of_existence.{u} (r:=2) (k:=3) (by decide) (by decide) (by decide) ep dp]
    with v result
  intro residue
  have ok : (v+1)%6=2 ∨ (v+1)%6=4 := by omega
  obtain ⟨Q,hQ⟩ := (Fourfold.quadruple_spectrum (v+1)).mpr (Or.inr ok)
  have ex := Cyclotomy.derive_design (r:=2) (k:=3) hQ
  have rate : fullRate 2 3=1/12 := by norm_num [fullRate,Nat.factorial]
  simpa only [rate,show denseDegree 2 3=2 by decide] using result ex

theorem four_point_pair_collisions {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, (v%12=1 ∨ v%12=4) →
      admissibleProfile.{u} v 2 4 1 (1/12) η δ := by
  filter_upwards [profiles_of_existence.{u} (r:=2) (k:=4) (by decide) (by decide) (by decide) ep dp]
    with v result
  intro residue
  have rate : fullRate 2 4=1/12 := by norm_num [fullRate,Nat.factorial]
  simpa only [rate,show denseDegree 2 4=1 by decide] using result (Quartet.hanani residue)

theorem quadruple_system_collisions {η δ : ℝ} (ep : 0<η) (dp : 0<δ) :
    ∀ᶠ v : ℕ in atTop, (v%6=2 ∨ v%6=4) →
      admissibleProfile.{u} v 3 4 3 (1/48) η δ := by
  filter_upwards [profiles_of_existence.{u} (r:=3) (k:=4) (by decide) (by decide) (by decide) ep dp]
    with v result
  intro residue
  have rate : fullRate 3 4=1/48 := by norm_num [fullRate,Nat.factorial]
  simpa only [rate,show denseDegree 3 4=3 by decide] using
    result ((Fourfold.quadruple_spectrum v).mpr (Or.inr residue))

#print axioms admissibleProfile
#print axioms profiles_of_existence
#print axioms triple_system_collisions
#print axioms four_point_pair_collisions
#print axioms quadruple_system_collisions
end
end Erdos722.DenseRegularCollisions
