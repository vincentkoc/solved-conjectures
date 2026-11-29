import Green51CriticalQuotaMoments
import Green51UniformPoissonInversion

/-! # Poisson point probabilities under uniform simultaneous balanced sampling -/

open scoped Pointwise

open Filter Real Finset Green51PartitionFailure
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem quota_poisson_of_load {V : ℕ → Type*} [∀ n,AddCommGroup (V n)]
    [∀ n,Module (ZMod 2) (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (V n)]
    (L K : ℕ → ℕ) (f : ∀ n,V n → Fin (L n)) {lam : ℝ}
    (grow : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (sites : Tendsto (fun n => L n*(Fintype.card (V n)-1)) atTop atTop)
    (kp : ∀ᶠ n in atTop,1 ≤ K n)
    (size : ∀ᶠ n in atTop,∀ i,K n ≤ (word_cell (f n) i).card ∧ (word_cell (f n) i).card ≤ K n+1)
    (small : Tendsto (fun n => (K n:ℝ)/Fintype.card (V n)) atTop (𝓝 0))
    (tiny : Tendsto (fun n => ((K n:ℝ)+1)^3/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0))
    (mass : Tendsto (fun n => ((L n*(Fintype.card (V n)-1):ℕ):ℝ)*
      exp (-((K n:ℝ)^2/(2*Fintype.card (V n))))) atTop (𝓝 lam)) (b : ℕ) :
    Tendsto (fun n => quota_frequency (f n) (fun w => (missing_pairs w).card=b)) atTop
      (𝓝 (lam^b/b.factorial*exp (-lam))) := by
  have mom := quota_moment_limit L K f grow sites kp size small tiny mass
  have h := point_law_of_moments (fun n (w : quota_words (f n)) => (missing_pairs w.val).card)
    lam mom b
  apply h.congr
  intro n
  exact quota_event_mean (f n) (fun w => (missing_pairs w).card=b)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.quota_poisson_of_load
