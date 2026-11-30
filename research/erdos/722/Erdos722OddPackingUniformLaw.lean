import Erdos722OddPairAtomLaw
import Erdos722OddPairMeanApproximation
import Erdos722OddUnmarkedResidual
import Erdos722RegularPackingProbability

/-! Uniform limiting regular packing probability for a prescribed partial Steiner system,
at odd critical size k = 2r+1. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv Filter Topology ProbabilityTheory RegularPoisson PoissonOverlap HigherRegularPacking
open scoped Classical
noncomputable section

def oddLawBound (v r : ℕ) : ℝ :=
  4*(2*(oddCouplingBudget (2*r+1):ℝ)/v+oddMeanEnvelope v r)

theorem odd_law_bound_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => oddLawBound v r) atTop (𝓝 0) := by
  have d := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (2*(oddCouplingBudget (2*r+1):ℝ))
  simpa only [oddLawBound,add_zero,mul_zero] using ((d.add (odd_mean_envelope_vanish rank)).const_mul 4)

variable {G : Type*} [Group G] [Fintype G]

theorem disjoint_pair_law_bound {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r+1) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (large : 8*(2*r+1)≤Fintype.card G) (close : oddMeanEnvelope (Fintype.card G) r≤1/2) :
    (∑' j,|markedAtom (orientedSources D) (regularPairTargets G (2*r+1)) j-poissonAtom (oddRate D r) j|)≤
      oddLawBound (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r+1
  let P := orientedSources D
  let T := regularPairTargets G k
  let rate := oddRate D r
  let μ := markedMean P T k k 0
  have lim : 0≤rate ∧ rate≤1/2 := odd_rate_range rank D uniform thin (by omega)
  have small : rate<1 := by linarith only [lim.2]
  have err : |μ-rate|≤oddMeanEnvelope v r := odd_mean_approximation rank D uniform thin (by omega)
  have mc : μ≤1 := by linarith only [(le_abs_self _).trans err,lim.2,close]
  have cmp := odd_marked_poisson_l1 (by omega : 0<r) (rfl : k=2*r+1) D uniform thin large P
    (fun _ h => (oriented_source_data D h).1) (fun _ h => (oriented_source_data D h).2.1)
    (fun _ h => (oriented_source_data D h).2.2) lim.1 small
  have upper : 2*(oddCouplingBudget k:ℝ)*μ/v+|μ-rate|≤2*(oddCouplingBudget k:ℝ)/v+oddMeanEnvelope v r := by
    apply add_le_add _ err
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) mc) (Nat.cast_nonneg _)
  have pos : 0≤2*(oddCouplingBudget k:ℝ)/v+oddMeanEnvelope v r :=
    add_nonneg (by positivity) ((abs_nonneg _).trans err)
  apply cmp.trans
  change 2*((2*(oddCouplingBudget k:ℝ)*μ/v+|μ-rate|)/(1-rate))≤4*(2*(oddCouplingBudget k:ℝ)/v+oddMeanEnvelope v r)
  apply (show 2*((2*(oddCouplingBudget k:ℝ)*μ/v+|μ-rate|)/(1-rate))≤
      2*((2*(oddCouplingBudget k:ℝ)/v+oddMeanEnvelope v r)/(1/2)) from
    mul_le_mul_of_nonneg_left (div_le_div₀ pos upper (by norm_num) (by linarith only [lim.2])) (by norm_num)).trans_eq
  ring

theorem odd_zero_fraction (D : Finset (Finset G)) (k : ℕ) :
    markedAtom (orientedSources D) (regularPairTargets G k) 0=
      ((markedZero D k).card:ℝ)/(Fintype.card G).factorial := by
  simp only [markedAtom,histogram,markedZero,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,Fintype.card_perm]

omit [Group G] in
theorem marked_zero_atom_error (P T : Finset (Finset G × Finset G)) {rate : ℝ} (nn : 0≤rate) :
    |markedAtom P T 0-Real.exp (-rate)|≤∑' j,|markedAtom P T j-poissonAtom rate j| := by
  have pm : HasSum (markedAtom P T) 1 := by
    rw [←marked_atom_mass P T]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    exact marked_atom_support P T (by simpa [Nat.lt_succ_iff] using hj)
  have qm : HasSum (poissonAtom rate) 1 := hasSum_one_poissonMeasure ⟨rate,nn⟩
  have sm : Summable (fun j => |markedAtom P T j-poissonAtom rate j|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (pm.summable.sub qm.summable).norm
  simpa [poissonAtom] using sm.le_tsum 0 (fun j _ => abs_nonneg _)

theorem odd_packing_probability {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r+1) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (large : 8*(2*r+1)≤Fintype.card G) (close : oddMeanEnvelope (Fintype.card G) r≤1/2) :
    |packingFraction D-Real.exp (-(oddRate D r))|≤oddResidualBound (Fintype.card G) r (2*r+1)+
      oddLawBound (Fintype.card G) r := by
  let k := 2*r+1
  let v := Fintype.card G
  let Z := markedZero D k
  let S := successfulLabels D
  let F : ℝ := v.factorial
  have fp : 0<F := by dsimp [F];positivity
  have counts := odd_success_zero_counts D uniform thin
  have low : (S.card:ℝ)≤Z.card := by exact_mod_cast counts.1
  have high : (Z.card:ℝ)≤S.card+(oddExceptional D r k).card := by exact_mod_cast counts.2
  have gap : |packingFraction D-markedAtom (orientedSources D) (regularPairTargets G k) 0|≤oddResidualBound v r k := by
    rw [odd_zero_fraction]
    change |(S.card:ℝ)/F-Z.card/F|≤_
    rw [abs_sub_comm,←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr low) fp.le)]
    exact (div_le_div_of_nonneg_right (by linarith only [high] : (Z.card:ℝ)-S.card≤(oddExceptional D r k).card) fp.le).trans
      (odd_exceptional_fraction D uniform thin (by omega) (by omega) (by omega))
  have nn := (odd_rate_range rank D uniform thin (by omega)).1
  exact (abs_sub_le ..).trans (add_le_add gap ((marked_zero_atom_error _ _ nn).trans
    (disjoint_pair_law_bound rank D uniform thin large close)))

theorem uniform_odd_pair_distribution {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=2*r+1) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        (∑' j,|markedAtom (orientedSources D) (regularPairTargets G (2*r+1)) j-poissonAtom (oddRate D r) j|)<ε := by
  filter_upwards [eventually_ge_atTop (8*(2*r+1)),(odd_mean_envelope_vanish rank).eventually_lt_const
    (show (0:ℝ)<1/2 by norm_num),(odd_law_bound_vanish rank).eventually_lt_const ep] with v large close err
  intro G _ _ eq D uniform thin
  subst v
  exact (disjoint_pair_law_bound rank D uniform thin large close.le).trans_lt err

theorem uniform_odd_regular_success {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=2*r+1) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        |packingFraction D-Real.exp (-(oddRate D r))|<ε := by
  have err := (odd_residual_vanish rank).add (odd_law_bound_vanish rank)
  rw [add_zero] at err
  filter_upwards [eventually_ge_atTop (8*(2*r+1)),(odd_mean_envelope_vanish rank).eventually_lt_const
    (show (0:ℝ)<1/2 by norm_num),err.eventually_lt_const ep] with v large close error
  intro G _ _ eq D uniform thin
  classical
  subst v
  exact (odd_packing_probability rank D uniform thin large close.le).trans_lt error

#print axioms oddLawBound
#print axioms odd_law_bound_vanish
#print axioms disjoint_pair_law_bound
#print axioms odd_zero_fraction
#print axioms marked_zero_atom_error
#print axioms odd_packing_probability
#print axioms uniform_odd_pair_distribution
#print axioms uniform_odd_regular_success
end
end Erdos722.OddRegularPoisson
