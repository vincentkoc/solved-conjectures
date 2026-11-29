import Green51RootedFactorialLimits
import Green51RootedOmissionSieve

/-! # Local probabilities for an arbitrary specified missing configuration -/

open scoped Pointwise

open Finset Filter Real Green51PoissonRows
open scoped Classical BigOperators Topology
namespace Green51BalancedOmissions
variable {X ι : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (ι n)]

theorem rooted_partial_limit (U S : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ}
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (inc : uniform_inclusions U D lam)
    (b : ℕ) (valid : ∀ᶠ n in atTop,S n∈(U n).powersetCard b) (k : ℕ) :
    Tendsto (fun n => ((U n).card:ℝ)^b*rooted_partial (U n) (S n) (D n) k) atTop
      (𝓝 (lam^b*poissonPartial lam 0 k)) := by
  have terms (j : ℕ) := (scaled_rooted_moments U S D grow inc b valid j).const_mul ((-1:ℝ)^j)
  have lim := tendsto_finsetSum (range (k+1)) (fun j _ => terms j)
  have value : ∑ j∈range (k+1),(-1:ℝ)^j*(lam^(b+j)/(j.factorial:ℝ))=lam^b*poissonPartial lam 0 k := by
    unfold poissonPartial
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add,show -lam=(-1)*lam by ring,mul_pow]
    ring
  rw [value] at lim
  apply lim.congr
  intro n
  dsimp [rooted_partial]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem exact_configuration_limit (U S : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ}
    (grow : Tendsto (fun n => (U n).card) atTop atTop)
    (sub : ∀ n x,D n x⊆U n) (inc : uniform_inclusions U D lam)
    (b : ℕ) (valid : ∀ᶠ n in atTop,S n∈(U n).powersetCard b) :
    Tendsto (fun n => ((U n).card:ℝ)^b*event_mean (fun x => D n x=S n)) atTop
      (𝓝 (lam^b*exp (-lam))) := by
  have even : Tendsto (fun k : ℕ => 2*k) atTop atTop := tendsto_atTop_mono (f:=id) (fun k => by dsimp;omega) tendsto_id
  have odd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := tendsto_atTop_mono (f:=fun k : ℕ => 2*k) (fun k => by omega) even
  have ser := (poisson_series_limit lam 0).const_mul (lam^b)
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at ser
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := ((ser.comp odd).eventually_const_lt hx).exists
    filter_upwards [(rooted_partial_limit U S D grow inc b valid (2*k+1)).eventually_const_lt hk] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (exact_set_brackets (U n) (S n) (D n) (sub n) k).1 (by positivity))
  · intro x hx
    obtain ⟨k,hk⟩ := ((ser.comp even).eventually_lt_const hx).exists
    filter_upwards [(rooted_partial_limit U S D grow inc b valid (2*k)).eventually_lt_const hk] with n hn
    exact (mul_le_mul_of_nonneg_left (exact_set_brackets (U n) (S n) (D n) (sub n) k).2 (by positivity)).trans_lt hn

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.rooted_partial_limit
#print axioms Green51BalancedOmissions.exact_configuration_limit
