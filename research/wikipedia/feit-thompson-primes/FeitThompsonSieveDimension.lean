import FeitThompsonRootMass

/-! # The square-logarithmic lower bound for the cyclotomic sieve product -/

open Finset Real
namespace FeitThompsonPrimeConjecture.PrimeRows

private theorem local_bounds {p ℓ : ℕ} (hp : p.Prime) (hl : 2*p<ℓ) :
    let k := (rootCount p ℓ:ℝ)
    0<1+k/((ℓ:ℝ)-k) ∧ k/ℓ ≤ log (1+k/((ℓ:ℝ)-k)) := by
  let k := (rootCount p ℓ:ℝ)
  have kl : k<(ℓ:ℝ) := by
    have h := root_le hp ℓ
    dsimp only [k]
    exact_mod_cast (by omega : rootCount p ℓ<ℓ)
  have k0 : 0≤k := Nat.cast_nonneg _
  have lp : (0:ℝ)<ℓ := k0.trans_lt kl
  have den := sub_pos.mpr kl
  have f : 0<1+k/((ℓ:ℝ)-k) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg k0 den.le)
  refine ⟨f,?_⟩
  have e : 1+k/((ℓ:ℝ)-k)=(ℓ:ℝ)/(ℓ-k) := by field_simp [den.ne']; ring
  have h := one_sub_inv_le_log_of_pos f
  rw [e,inv_div] at h
  have ratio : 1-((ℓ:ℝ)-k)/ℓ=k/ℓ := by field_simp [lp.ne']; ring
  rw [ratio] at h
  change k/ℓ ≤ log (1+k/((ℓ:ℝ)-k))
  rwa [e]

theorem mass_positive {p : ℕ} (hp : p.Prime) (z : ℕ) : 0 < mass p z :=
  prod_pos fun _ hl => (local_bounds hp (mem_filter.mp hl).2).1

theorem sieve_dimension_two {p : ℕ} (hp : p.Prime) :
    ∃ M : ℝ, 0<M ∧ ∀ z : ℕ, 1≤log (z:ℝ) → (log z)^2 ≤ M*mass p z := by
  obtain ⟨C,_,lower⟩ := logarithmic_root_mass hp
  refine ⟨exp C,exp_pos _,?_⟩
  intro z hz
  have logpos : 0<log (z:ℝ) := lt_of_lt_of_le zero_lt_one hz
  have logM : ∑ ℓ ∈ auxPrimes p z, (rootCount p ℓ:ℝ)/ℓ ≤ log (mass p z) := by
    rw [mass,log_prod (s:=auxPrimes p z) (f:=fun ℓ => 1+(rootCount p ℓ:ℝ)/((ℓ:ℝ)-rootCount p ℓ)) (fun ℓ h => (local_bounds hp (mem_filter.mp h).2).1.ne')]
    exact sum_le_sum fun ℓ h => (local_bounds hp (mem_filter.mp h).2).2
  have h : log (log z)+log (log z) ≤ C+log (mass p z) := by
    linarith only [lower z hz,logM]
  have e := exp_le_exp.mpr h
  rw [exp_add,exp_log logpos,exp_add,exp_log (mass_positive hp z),←sq] at e
  exact e

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.mass_positive
#print axioms FeitThompsonPrimeConjecture.PrimeRows.sieve_dimension_two
