import HosoyaSplitFixedSourceDensity
import HosoyaSplitSieveLoss

/-! Finite source tests approximate the split divisor density with
arbitrarily small total error from the depth cutoff. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset Real Filter PrimaryObstructions OddHosoyaAction Erdos478.GapDensity
open scoped Classical Topology
noncomputable section

abbrev splitConstant : ℝ := (712671/1569610:ℝ)*stephens

def depthMass (S : Finset Nat.Primes) (k : ℕ) : ℝ :=
  ∑ l∈S, sourceDensity (l.val^(k+1))

theorem depthMass_zero (S : Finset Nat.Primes) : Tendsto (depthMass S) atTop (𝓝 0) := by
  have each (l : Nat.Primes) : Tendsto (fun k => sourceDensity (l.val^(k+1))) atTop (𝓝 0) := by
    have pow := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast l.property.one_lt : (1:ℝ)<l.val)
    have h := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop (pow.comp (tendsto_add_atTop_nat 1))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun k => (sourceDensity_bound (pow_pos l.property.pos (k+1))).1
    · filter_upwards with k
      simpa using (sourceDensity_bound (pow_pos l.property.pos (k+1))).2
  unfold depthMass
  simpa only [sum_const_zero] using tendsto_finsetSum S (fun l _ => each l)

theorem depth_share (pit : DegreeOnePrimeIdealTheorem) (S : Finset Nat.Primes) (k : ℕ) :
    Tendsto (fun X => ∑ l∈S, share (sourceTest (l.val^(k+1))) X) atTop (𝓝 (depthMass S k)) :=
  tendsto_finsetSum S (fun l _ => source_share pit (pow_pos l.property.pos _))

theorem lower_box (Y : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ (S : Finset Nat.Primes) (k : ℕ), (∀ l : Nat.Primes,l.val≤Y → l∈S) ∧
      splitConstant-ε < fieldSum S k ∧ depthMass S k<ε := by
  let T : Finset Nat.Primes := Y.primesLE.subtype Nat.Prime ∪ {pTwo,pFive,pEleven}
  have lim : Tendsto (fun S : Finset Nat.Primes => (712671/1569610:ℝ)*(∏ p∈S,(1-fullMass p.val)))
      atTop (𝓝 splitConstant) := tendsto_const_nhds.mul stephens_converges
  obtain ⟨S,approx,sub⟩ := ((lim.eventually_const_lt (show splitConstant-ε/2<splitConstant by linarith)).and
    (eventually_ge_atTop T)).exists
  have two : pTwo∈S := sub (mem_union_right _ (by simp))
  have five : pFive∈S := sub (mem_union_right _ (by simp))
  have eleven : pEleven∈S := sub (mem_union_right _ (by simp))
  rw [←full_value S two five eleven] at approx
  have near := (at_full_depth S two five eleven).eventually_const_lt
    ((sub_lt_sub_left (show ε/2 < ε by linarith) splitConstant).trans approx)
  obtain ⟨k,inbox,small⟩ := (near.and (((depthMass_zero S).comp (tendsto_add_atTop_nat 1)).eventually_lt_const ep)).exists
  exact ⟨S,k+1,fun l le => sub (mem_union_left _ (Finset.mem_subtype.mpr (Nat.mem_primesLE.mpr ⟨le,l.property⟩))),inbox,small⟩

#print axioms depthMass_zero
#print axioms depth_share
#print axioms lower_box
end
end Arxiv.«2211.10788».HosoyaSplitDensity
