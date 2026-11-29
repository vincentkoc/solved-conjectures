import Green51ExactConfigurationLimits

/-! # Uniform error on every fixed level of the configuration space -/

open scoped Pointwise

open Filter Real Finset
open scoped Classical Topology
namespace Green51BalancedOmissions

theorem configuration_errors {X ι : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (ι n)]
    (U : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ}
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (sub : ∀ n x,D n x⊆U n)
    (inc : uniform_inclusions U D lam) (b : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n in atTop,∀ S∈(U n).powersetCard b,
      |((U n).card:ℝ)^b*event_mean (fun x => D n x=S)-lam^b*exp (-lam)| < ε := by
  classical
  let e := fun n (S : Finset (ι n)) => |((U n).card:ℝ)^b*event_mean (fun x => D n x=S)-lam^b*exp (-lam)|
  let level := fun n => (U n).powersetCard b
  have best (n : ℕ) : ∃ S : Finset (ι n), (level n).Nonempty →
      S∈level n ∧ ∀ J∈level n,e n J ≤ e n S := by
    by_cases h : (level n).Nonempty
    · obtain ⟨S,hS,hm⟩ := (level n).exists_max_image (e n) h
      exact ⟨S,fun _ => ⟨hS,hm⟩⟩
    · exact ⟨∅,fun hn => (h hn).elim⟩
  choose S hS using best
  have non : ∀ᶠ n in atTop,(level n).Nonempty := (grow.eventually_ge_atTop b).mono fun _ h => powersetCard_nonempty.mpr h
  have lim := exact_configuration_limit U S D grow sub inc b (non.mono fun n h => (hS n h).1)
  have err : Tendsto (fun n => e n (S n)) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (lim.sub (tendsto_const_nhds (x:=lam^b*exp (-lam)))).abs
  filter_upwards [non,err.eventually_lt_const ep] with n hn he
  intro J hJ
  exact ((hS n hn).2 J hJ).trans_lt he

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.configuration_errors
