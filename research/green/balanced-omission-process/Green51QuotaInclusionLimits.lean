import Green51CriticalQuotaMoments
import Green51UniformInclusionLaws

/-! # Uniform inclusion estimates for prescribed labelled omissions -/

open scoped Pointwise

open Filter Real Finset Green51PartitionFailure
open scoped Classical Topology
namespace Green51BalancedOmissions

theorem quota_uniform_inclusions {V : ℕ → Type*} [∀ n,AddCommGroup (V n)]
    [∀ n,Module (ZMod 2) (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (V n)]
    (L K : ℕ → ℕ) (f : ∀ n,V n → Fin (L n)) {lam : ℝ}
    (grow : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (kp : ∀ᶠ n in atTop,1 ≤ K n)
    (size : ∀ᶠ n in atTop,∀ i,K n ≤ (word_cell (f n) i).card ∧ (word_cell (f n) i).card ≤ K n+1)
    (small : Tendsto (fun n => (K n:ℝ)/Fintype.card (V n)) atTop (𝓝 0))
    (tiny : Tendsto (fun n => ((K n:ℝ)+1)^3/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0))
    (mass : Tendsto (fun n => ((L n*(Fintype.card (V n)-1):ℕ):ℝ)*
      exp (-((K n:ℝ)^2/(2*Fintype.card (V n))))) atTop (𝓝 lam)) :
    uniform_inclusions (fun n => pair_space (V n) (L n)) (fun n (w : quota_words (f n)) => missing_pairs w.val) lam := by
  intro r
  let N := fun n => Fintype.card (V n)
  let M := fun n => L n*(N n-1)
  let a := fun n => (K n:ℝ)^2/(2*N n)
  let E := fun n => (r:ℝ)*balanced_error (N n) (K n) r
  have ez : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using (balanced_error_limit (fun n => (N n:ℝ)) (fun n => (K n:ℝ)) r grow small tiny).const_mul (r:ℝ)
  have limit (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
      Tendsto (fun n => (M n:ℝ)^r * exp (-(r:ℝ)*a n+e n)) atTop (𝓝 (lam^r)) := by
    have h := (mass.pow r).mul (continuous_exp.continuousAt.tendsto.comp he)
    rw [exp_zero,mul_one] at h
    apply h.congr
    intro n
    change ((M n:ℝ)*exp (-a n))^r*exp (e n)=_
    rw [mul_pow,←exp_nat_mul,exp_add,show (r:ℝ)*(-a n)= -(r:ℝ)*a n by ring,mul_assoc]
  refine ⟨_,_,limit (fun n => -E n) (by simpa using ez.neg),limit E ez,?_⟩
  filter_upwards [kp,size,sampling_room N K r grow small] with n hk hs hr
  intro J hJ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
  have h := quota_missing_bounds (f n) (K n) hk hs J sub (sz ▸ hr)
  rw [sz] at h
  rw [pair_space_card,quota_event_mean (f n) (fun w => J⊆missing_pairs w)]
  exact ⟨mul_le_mul_of_nonneg_left (by simpa only [sub_eq_add_neg] using h.1) (by positivity),
    mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.quota_uniform_inclusions
