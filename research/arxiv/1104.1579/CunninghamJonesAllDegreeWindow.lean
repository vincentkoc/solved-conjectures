import CunninghamJonesWildTowerCost
import CunninghamJonesDyadicDegreeDensity

/-! A natural-density-one set of positive Jones degrees reaches every subquadratic log power. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem positive_near_square_degree_density :
    Tendsto (fun X : ℕ => (((Icc 1 X).filter positiveNearSquareDegree).card:ℝ)/X) atTop (𝓝 1) := by
  apply all_degree_density_of_odd_parts _ compositeDegreeExceptions composite_degree_exception_density
  filter_upwards [log_two_tendsto.eventually_ge_atTop 2,
    (order_scale_grows.comp log_two_tendsto).eventually_ge_atTop 2] with X nl ul
  intro d odd dx avoid h
  let n := Nat.log 2 X
  let u := degreeOrderScale n
  change d∉range (2^(n/2)) ∪ (heavyDegreeParts X u ∪ orderExceptions X u) at avoid
  have hi : n/2≤Nat.log 2 d := (Nat.le_log_iff_pow_le (by decide : 1<2) odd.pos.ne').mpr
    (le_of_not_gt fun low => avoid (mem_union_left _ (mem_range.mpr low)))
  have small : smallPrimePart (2^(u^6)) d≤2^(u^7) := by
    apply le_of_not_gt
    intro low
    exact avoid (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨odd.pos,by omega⟩,low.le⟩)))
  exact wild_tower_cost odd (certificate_outside_order_exceptions odd dx nl ul hi u rfl small
    (fun bad => avoid (mem_union_right _ (mem_union_right _ bad)))) h

theorem all_degree_near_square_jones :
    ∃ G : ℕ→Prop, (∀ j,G j → 0<j) ∧
      Tendsto (fun X : ℕ => (((Icc 1 X).filter G).card:ℝ)/X) atTop (𝓝 1) ∧
      Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ∀ j : ℕ,G j →
        j≤nearSquareCutoff (Nat.log 2 t) →
        Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)))).card:ℝ)/
          (oddParameters T).card) atTop (𝓝 1) ∧
      ∀ s : ℝ, s<2 → Tendsto (fun T : ℕ => (((oddParameters T).filter (stableCompositePower s G)).card:ℝ)/
        (oddParameters T).card) atTop (𝓝 1) := by
  have stable := stable_at_near_square_of_cost positiveNearSquareDegree (fun _ h => h)
  refine ⟨positiveNearSquareDegree,fun _ h => h.1,positive_near_square_degree_density,stable,?_⟩
  intro s sub
  apply promote_parameter_density stable
  filter_upwards [log_two_tendsto.eventually (cutoff_covers_subsquare sub)] with t cap
  intro all j good small
  exact all j good (cap j small)

#print axioms positive_near_square_degree_density
#print axioms all_degree_near_square_jones
end
end CunninghamChain.JonesFactorCounting
