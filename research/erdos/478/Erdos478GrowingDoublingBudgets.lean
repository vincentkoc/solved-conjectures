import Erdos478SublinearDoublingDensity

/-! One monotone stage controls the doubling constant, size exponent,
number of deletions and remaining deficit. Monotonicity of the stage
events is needed only at primes. -/
namespace Erdos478.DoublingErasures
open Finset Filter Topology Real PrimeSpacing GapDensity
open scoped Classical Pointwise
noncomputable section

theorem prime_diagonal (P : ℕ → ℕ → Prop)
    (nested : ∀ {i j},i≤j → ∀ p,p.Prime → P j p → P i p)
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
      exact mem_filter.mpr ⟨pr,nested (mono (Nat.mem_primesLE.mp pr).1) p (Nat.mem_primesLE.mp pr).2 h⟩)
  · intro a ha
    filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X pc
    apply lt_of_le_of_lt _ ha
    apply (div_le_one (Nat.cast_pos.mpr pc)).mpr
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

theorem carrier_mono_at_prime {p i j : ℕ} (pr : p.Prime) (le : i≤j) {w : Finset ℕ}
    (small : HasCarrier p i i w) : HasCarrier p j j w := by
  obtain ⟨C,dbl,lim,inc⟩ := small
  let : NeZero p := ⟨pr.ne_zero⟩
  have cap : C.card≤p := by simpa only [ZMod.card] using card_le_univ C
  refine ⟨C,dbl.trans (Nat.mul_le_mul_right _ le),?_,inc⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show i+d+1=i+1+d by omega,pow_add C.card (i+1) d,pow_add p i d]
  exact Nat.mul_le_mul lim (Nat.pow_le_pow_left cap d)

theorem growing_doubling_stages (pit : DegreeOnePrimeIdealTheorem) :
    ∃ L : ℕ → ℕ,Monotone L ∧ Tendsto L atTop atTop ∧
      Tendsto (fun X => primeFraction X (fun p => Survival (L p) (L p) (L p) (L p) p)) atTop (𝓝 1) := by
  apply prime_diagonal (fun n p => Survival n n n n p) _ (fun n => fixed_carrier_density pit n n n n)
  intro i j le p pr good J half W count carriers
  exact (Nat.add_le_add_left le _).trans (good J half W (count.trans le)
    (fun w hw => carrier_mono_at_prime pr le (carriers w hw)))

#print axioms prime_diagonal
#print axioms carrier_mono_at_prime
#print axioms growing_doubling_stages
end
end Erdos478.DoublingErasures
