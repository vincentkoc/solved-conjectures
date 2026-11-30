import Erdos722HigherRankPrescribedGroups
import Erdos722ProjectiveSublines

/-! Witt subline systems give an unconditional infinite family for the general regular-orbit theorem. -/
namespace Erdos722.HigherRegularPacking
open Finset Filter Topology RegularPacking
open scoped Classical
noncomputable section

theorem eventual_prescribed_existence_iff {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∀ᶠ v : ℕ in atTop,(∃ D : Finset (Finset (Fin v)),D.IsBlockDesign r k) ↔
      ∃ D : Finset (Finset (Fin v)),D.IsBlockDesign r k ∧
        ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v → HasDisjointRightTranslates D G := by
  filter_upwards [eventually_pack_every_prescribed_design rank large] with v works
  exact ⟨fun ⟨D,des⟩ => ⟨D,des,works D des⟩,fun ⟨D,des,_⟩ => ⟨D,des⟩⟩

theorem prescribed_groups_of_admissible_existence {r k : ℕ} (rank : 2≤r) (large : 2*r<k)
    (existence : ∀ᶠ n : ℕ in atTop,(∀ i<r,(k-i).choose (r-i)∣(n-i).choose (r-i)) →
      ∃ H : Finset (Finset (Fin n)),H.IsBlockDesign r k) :
    ∀ᶠ n : ℕ in atTop,(∀ i<r,(k-i).choose (r-i)∣(n-i).choose (r-i)) →
      ∃ H : Finset (Finset (Fin n)),H.IsBlockDesign r k ∧
        ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=n → HasDisjointRightTranslates H G := by
  filter_upwards [existence,eventual_prescribed_existence_iff rank large] with n available pack
  exact fun ad => pack.mp (available ad)

theorem subline_prescribed_regular_groups (p e : ℕ) [Fact p.Prime] (ep : 0<e) (width : 7≤p^e) :
    ∀ᶠ d : ℕ in atTop,∃ D : Finset (Finset (Fin ((p^e)^d+1))),D.IsBlockDesign 3 (p^e+1) ∧
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=(p^e)^d+1 → HasDisjointRightTranslates D G := by
  let q := p^e
  have qpos : 1<q := by dsimp [q];omega
  have grow : Tendsto (fun d : ℕ => q^d+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with d hd
    have := Nat.lt_pow_self (n:=d) qpos
    omega
  have works := grow.eventually (eventual_prescribed_existence_iff (r:=3) (k:=q+1) (by decide) (by dsimp [q];omega))
  filter_upwards [works,eventually_gt_atTop 0] with d pack dp
  exact pack.mp (Sublines.exists_prime_power_subline_design p e d ep dp)

theorem rank_three_eight_failure_bound {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),D.IsBlockDesign 3 8 →
        ((failingLabels D).card:ℝ)/v.factorial<5/16+ε := by
  have val : boundaryCost 3 8=5/16 := by norm_num [boundaryCost,evenBoundary]
  filter_upwards [uniform_partial_failure_bound (r:=3) (k:=8) (by decide) (by decide) ep] with v bound
  intro G _ _ order D des
  rw [←val]
  apply bound G order D des.1
  intro A a B b ne
  by_contra! big
  exact ne (BlockRefinements.unique_carrier des big a b inter_subset_left inter_subset_right)

#print axioms eventual_prescribed_existence_iff
#print axioms prescribed_groups_of_admissible_existence
#print axioms subline_prescribed_regular_groups
#print axioms rank_three_eight_failure_bound
end
end Erdos722.HigherRegularPacking
