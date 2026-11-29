import Green53FrameTrialTransfer
import Green53EmptyTrialLimit
import Green53MedianBlockingLaw

/-! # Placing the successful quotient in the original coordinate system -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2

theorem combine_tests {K n : ℕ} {A P Q : (Fin K→Frame n)→Prop} (impl : ∀ b,P b → Q b → A b) :
    fail_share K n A≤fail_share K n P+fail_share K n Q := by
  rw [failure_mass,failure_mass,failure_mass,←flag_mean,←flag_mean,←flag_mean,←avg_add]
  apply avg_mono
  intro b
  by_cases p : P b <;> by_cases q : Q b
  · simp [flag,p,q,impl b p q]
  all_goals by_cases a : A b <;> simp [flag,p,q,a]

theorem trial_limit {d K : ℕ} (dim : 2≤d) (phase : 1<loss_rate K d) (a : Cube d) :
    Tendsto (fun n => fail_share K n (admits a)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => n-d) atTop atTop := tendsto_atTop.mpr (fun m =>
    eventually_atTop.mpr ⟨m+d,fun x hx => by omega⟩)
  have limit := ((empty_limit dim phase a).comp grow).const_mul ((4:ℝ)^K)
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold fail_share; positivity)) _ (by simpa only [mul_zero] using limit)
  filter_upwards [eventually_ge_atTop d] with n dn
  let e : Cube n≃ₗ[F] Cube d×Cube (n-d) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega)
  simpa only [Function.comp_apply,Nat.sub_add_cancel dn] using frame_failure (K:=K) e a

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.combine_tests
#print axioms Green53MedianQuotientThreshold.trial_limit
