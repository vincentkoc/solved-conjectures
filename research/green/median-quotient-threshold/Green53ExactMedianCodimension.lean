import Green53MedianThresholdDimensions
import Green53FiniteThresholdBands
import Green53HalfSpaceThreshold

/-! # The exact maximum affine dimension for every fixed number of bases -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53MedianAffineBlocking Green53ExactMedianCaps
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2

theorem threshold_law {d K : ℕ} (positive : 0<K) (dim : 2≤d)
    (low : loss_rate K (d-1)<1) (hi : 1<loss_rate K d) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → double_dimension b c T=if n%2=0 then n-d else n-1)) atTop (𝓝 0) := by
  let a : Cube d := 1
  have nz : a≠0 := by
    intro eqn
    have h := congrFun eqn (⟨0,by omega⟩ : Fin d)
    exact one_ne_zero (α:=F) h
  have full := combined_limit K (d-1) low
  have avail := trial_limit dim hi a
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold fail_share; positivity)) _ (by simpa only [add_zero] using full.add avail)
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop K] with n dn kn
  apply combine_tests
  intro b base trial c T small
  split_ifs with even
  · obtain ⟨Q,onto,ok⟩ := trial
    apply le_antisymm
    · simpa only [Nat.sub_add_cancel (by omega : 1≤d)] using
        even_blocked_dimension even (by omega : d-1≤n) base.2 c T
    · exact flat_of_closed_trials base.1 Q onto a nz ok c T small
  · exact odd_dimension positive kn (by omega) base.1 c T small

theorem all_bases (K : ℕ) (positive : 0<K) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → double_dimension b c T=if n%2=0 then n-cutoff K else n-1)) atTop (𝓝 0) := by
  by_cases first : K=1
  · subst K; rw [cutoff_one]; exact one_or_two (Or.inl rfl)
  · obtain ⟨dim,low,hi⟩ := cutoff_phase (by omega : 2≤K)
    exact threshold_law positive dim low hi

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.threshold_law
#print axioms Green53MedianQuotientThreshold.all_bases
