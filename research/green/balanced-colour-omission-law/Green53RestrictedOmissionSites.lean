import Green51CriticalQuotaMoments
import Green51UniformInclusionLaws

/-! # Inclusion probabilities on arbitrary parts of a colour and direction grid -/

open scoped Pointwise

open Filter Real Finset Green51PartitionFailure
open scoped Classical Topology
namespace Green51BalancedOmissions

def restricted_pairs {ι : Type*} [DecidableEq ι] (U A : Finset ι) := A∩U

theorem restricted_event {X ι : Type*} [Fintype X] [DecidableEq ι] (J U : Finset ι)
    (sub : J⊆U) (D : X → Finset ι) :
    event_mean (fun x => J⊆restricted_pairs U (D x))=event_mean (fun x => J⊆D x) := by
  classical
  congr 1
  funext x
  exact propext ⟨fun h => h.trans inter_subset_left,fun h => subset_inter h sub⟩

theorem restricted_uniform_inclusions {V : ℕ → Type*} [∀ n,AddCommGroup (V n)]
    [∀ n,Module (ZMod 2) (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (V n)]
    (L K : ℕ → ℕ) (f : ∀ n,V n → Fin (L n)) (U : ∀ n,Finset (Fin (L n) × V n))
    (inside : ∀ᶠ n in atTop,U n⊆pair_space (V n) (L n)) {lam : ℝ}
    (grow : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (kp : ∀ᶠ n in atTop,1 ≤ K n)
    (size : ∀ᶠ n in atTop,∀ i,K n ≤ (word_cell (f n) i).card ∧ (word_cell (f n) i).card ≤ K n+1)
    (small : Tendsto (fun n => (K n:ℝ)/Fintype.card (V n)) atTop (𝓝 0))
    (tiny : Tendsto (fun n => ((K n:ℝ)+1)^3/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0))
    (rate : Tendsto (fun n => ((U n).card:ℝ)*exp (-((K n:ℝ)^2/(2*Fintype.card (V n))))) atTop (𝓝 lam)) :
    uniform_inclusions U (fun n (w : quota_words (f n)) => restricted_pairs (U n) (missing_pairs w.val)) lam := by
  intro r
  let N := fun n => Fintype.card (V n)
  let E := fun n => (r:ℝ)*balanced_error (N n) (K n) r
  have ez : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using (balanced_error_limit (fun n => (N n:ℝ)) (fun n => (K n:ℝ)) r grow small tiny).const_mul (r:ℝ)
  let B := fun n => ((U n).card:ℝ)*exp (-((K n:ℝ)^2/(2*N n)))
  have neg : Tendsto (fun n => exp (-E n)) atTop (𝓝 1) := by
    have h := continuous_exp.continuousAt.tendsto.comp ez.neg
    rw [neg_zero,exp_zero] at h
    exact h
  have pos : Tendsto (fun n => exp (E n)) atTop (𝓝 1) := by
    have h := continuous_exp.continuousAt.tendsto.comp ez
    rw [exp_zero] at h
    exact h
  refine ⟨fun n => (B n)^r*exp (-E n),fun n => (B n)^r*exp (E n),
    by simpa only [mul_one] using (rate.pow r).mul neg,by simpa only [mul_one] using (rate.pow r).mul pos,?_⟩
  filter_upwards [kp,size,sampling_room N K r grow small,inside] with n hk hs room grid
  intro J hJ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
  have h := quota_missing_bounds (f n) (K n) hk hs J (sub.trans grid) (sz ▸ room)
  rw [sz] at h
  rw [restricted_event J (U n) sub,quota_event_mean (f n) (fun w => J⊆missing_pairs w)]
  dsimp only [B]
  rw [mul_pow,←exp_nat_mul,mul_assoc,mul_assoc,←exp_add,←exp_add]
  simp only [mul_neg,←neg_mul,←sub_eq_add_neg]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.restricted_pairs
#print axioms Green51BalancedOmissions.restricted_event
#print axioms Green51BalancedOmissions.restricted_uniform_inclusions
