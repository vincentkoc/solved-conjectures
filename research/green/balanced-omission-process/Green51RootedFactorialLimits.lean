import Green51UniformInclusionLaws

/-! # Uniform placement of the marked omissions in every fixed factorial moment -/

open scoped Pointwise

open Finset Filter
open scoped Classical BigOperators Topology
namespace Green51BalancedOmissions

theorem scaled_rooted_moments {X ι : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (ι n)]
    (U S : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ}
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (inclusions : uniform_inclusions U D lam)
    (b : ℕ) (valid : ∀ᶠ n in atTop,S n∈(U n).powersetCard b) (j : ℕ) :
    Tendsto (fun n => ((U n).card:ℝ)^b*rooted_moment (U n) (S n) (D n) j) atTop
      (𝓝 (lam^(b+j)/(j.factorial:ℝ))) := by
  obtain ⟨lo,hi,lolim,hilim,bounds⟩ := inclusions (b+j)
  let m := fun n => (U n).card
  let f := fun n => (((m n-b).choose j:ℕ):ℝ)/(m n:ℝ)^j
  have count : Tendsto f atTop (𝓝 (1/(j.factorial:ℝ))) := (shifted_choose b j).comp grow
  have l := count.mul lolim
  have h := count.mul hilim
  rw [one_div,inv_mul_eq_div] at l h
  have both : ∀ᶠ n in atTop,f n*lo n ≤ (m n:ℝ)^b*rooted_moment (U n) (S n) (D n) j ∧
      (m n:ℝ)^b*rooted_moment (U n) (S n) (D n) j ≤ f n*hi n := by
    filter_upwards [valid,bounds,grow.eventually_gt_atTop 0] with n good key pos
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp good
    have kn := rooted_terms_bounds (U n) (S n) (D n) sub j (lo n) (hi n) (sz ▸ key)
    rw [sz] at kn
    have mp : 0<(m n:ℝ) := by exact_mod_cast pos
    dsimp only [f]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos mp _),le_div_iff₀ (pow_pos mp _)]
    have norm : (m n:ℝ)^b*rooted_moment (U n) (S n) (D n) j*(m n:ℝ)^j =
        (m n:ℝ)^(b+j)*rooted_moment (U n) (S n) (D n) j := by rw [pow_add];ring
    rwa [norm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l h (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.scaled_rooted_moments
