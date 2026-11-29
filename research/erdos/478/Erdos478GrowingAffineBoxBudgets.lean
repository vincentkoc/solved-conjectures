import Erdos478AffineBoxSpanPower

/-! One growing budget works for both the number of erased boxes and the
remaining factorial deficit on a set of relative prime density one. -/
namespace Erdos478.AffineEndpointSets
open Finset Filter Topology Real PrimeSpacing GapDensity
open scoped Classical
noncomputable section

private theorem diagonal (P : ℕ → ℕ → Prop)
    (nested : ∀ {i j},i≤j → ∀ p,P j p → P i p)
    (dense : ∀ k,Tendsto (fun X => primeFraction X (P k)) atTop (𝓝 1)) :
    ∃ L : ℕ → ℕ,Monotone L ∧ Tendsto L atTop atTop ∧
      Tendsto (fun X => primeFraction X (fun p => P (L p) p)) atTop (𝓝 1) := by
  have stages (k : ℕ) : ∃ t : ℕ,∀ X≥t,1-1/((k:ℝ)+1)<primeFraction X (P k) := by
    apply eventually_atTop.mp
    exact (dense k).eventually_const_lt (sub_lt_self _ (by positivity))
  choose cut valid using stages
  let L (X : ℕ) := Nat.findGreatest (fun k => cut k≤X) X
  have mono : Monotone L := fun _ _ le => Nat.findGreatest_mono (fun _ h => h.trans le) le
  have grows : Tendsto L atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [eventually_ge_atTop (max k (cut k))] with X big
    exact Nat.le_findGreatest ((le_max_left ..).trans big) ((le_max_right ..).trans big)
  refine ⟨L,mono,grows,?_⟩
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp grows)
  rw [sub_zero] at lim
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [lim.eventually_const_lt ha,eventually_ge_atTop (cut 0)] with X below big
    have reached : cut (L X)≤X := Nat.findGreatest_spec (P:=fun k => cut k≤X) (Nat.zero_le X) big
    apply (below.trans (valid _ _ reached)).trans_le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (show (Nat.primesLE X).filter (P (L X))⊆
        (Nat.primesLE X).filter (fun p => P (L p) p) from fun p hp => by
      obtain ⟨pr,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pr,nested (mono (Nat.mem_primesLE.mp pr).1) p h⟩)
  · intro a ha
    filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X pc
    apply lt_of_le_of_lt _ ha
    apply (div_le_one (Nat.cast_pos.mpr pc)).mpr
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

theorem growing_box_budgets (pit : DegreeOnePrimeIdealTheorem) (r : ℕ) (H : ℕ → ℕ)
    (thin : CriticalErasures.Subcritical (fun p => volume r (H p))) :
    ∃ L : ℕ → ℕ,Monotone L ∧ Tendsto L atTop atTop ∧
      Tendsto (fun X => primeFraction X (fun p => BoxSurvival r (L p) (L p) p (H p))) atTop (𝓝 1) := by
  apply diagonal (fun k p => BoxSurvival r k k p (H p)) _ (fun k => subcritical_density pit r H thin k k)
  intro i j le p good J half W count boxes
  exact (Nat.add_le_add_left le _).trans (good J half W (count.trans le) boxes)

#print axioms growing_box_budgets
end
end Erdos478.AffineEndpointSets
