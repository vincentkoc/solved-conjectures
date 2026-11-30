import CunninghamJonesIntrinsicDegreeCost
import CunninghamJonesCompositeDegreeExceptions
import CunninghamJonesTypicalDivisorWindow

/-! Density one of odd degrees with intrinsically small dyadic factor cost. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem near_square_degree_density :
    Tendsto (fun X : ℕ => (((oddParameters X).filter nearSquareDegree).card:ℝ)/(oddParameters X).card) atTop (𝓝 1) := by
  apply complement_density
  have lim := composite_degree_exception_density.const_mul (4:ℝ)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity) _ lim
  filter_upwards [eventually_ge_atTop (8:ℕ),log_two_tendsto.eventually_ge_atTop 2,
    (order_scale_grows.comp log_two_tendsto).eventually_ge_atTop 2] with X xl nlarge large
  let n := Nat.log 2 X
  let u := degreeOrderScale n
  have sub : (oddParameters X).filter (fun j => ¬nearSquareDegree j)⊆compositeDegreeExceptions X := by
    intro j hj
    obtain ⟨qual,bad⟩ := mem_filter.mp hj
    obtain ⟨range,_,odd⟩ := mem_filter.mp qual
    have jx : j≤X := by have := mem_range.mp range;omega
    by_contra avoid
    change j∉Finset.range (2^(n/2)) ∪ (heavyDegreeParts X u ∪ orderExceptions X u) at avoid
    have high : n/2≤Nat.log 2 j := by
      apply (Nat.le_log_iff_pow_le (by decide : 1<2) odd.pos.ne').mpr
      exact le_of_not_gt fun low => avoid (mem_union_left _ (mem_range.mpr low))
    have smooth : smallPrimePart (2^(u^6)) j≤2^(u^7) := by
      apply le_of_not_gt
      intro low
      exact avoid (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨odd.pos,by omega⟩,low.le⟩)))
    exact bad (outside_order_exceptions odd jx nlarge large high u rfl smooth
      (fun exc => avoid (mem_union_right _ (mem_union_right _ exc))))
  have denom : X≤4*(oddParameters X).card := by rw [odd_parameter_count];omega
  have op : 0<((oddParameters X).card:ℝ) := by exact_mod_cast (by omega : 0<(oddParameters X).card)
  have xp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  change _≤4*(_/(X:ℝ))
  rw [mul_div_assoc',div_le_div_iff₀ op xp]
  have count := (by exact_mod_cast card_le_card sub :
    (((oddParameters X).filter (fun j => ¬nearSquareDegree j)).card:ℝ)≤(compositeDegreeExceptions X).card)
  have den : (X:ℝ)≤4*(oddParameters X).card := by exact_mod_cast denom
  exact (mul_le_mul_of_nonneg_right count xp.le).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α:=ℝ) (compositeDegreeExceptions X).card)])

#print axioms near_square_degree_density
end
end CunninghamChain.JonesFactorCounting
