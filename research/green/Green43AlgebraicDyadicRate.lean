import Green43AlgebraicDyadicLower
import Green43AlgebraicDyadicUpper

/-! # Sharp dyadic order and the power-exponent consequence -/

namespace Green43AlgebraicDyadicRate

open Filter Finset Polynomial Real Green43 Green43AlgebraicDyadicWeights
  Green43AlgebraicDyadicLower Green43AlgebraicDyadicUpper
open scoped Classical Topology

/-- A polynomial certificate for the residue assignment on this prime window. -/
def Fits (N : ℕ) (lo hi : ℝ) (d h : ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree ≤ d ∧ (∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) ∧
    ∀ p : ℕ, p.Prime → lo ≤ (p:ℝ) → (p:ℝ) < hi → (p:ℤ) ∣ F.eval (a p)

theorem sharp (pop : Population) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (d h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      (let x := (N:ℝ)^α; (sievedCard N a x (2*x) : ℝ)*log N ≤ (4*log 4/α)*N) ∧
      (let x := (N:ℝ)^α; Fits N x (2*x) d h a → c*N ≤ sievedCard N a x (2*x)*log N) := by
  obtain ⟨c,cp,lim⟩ := lower pop ha ha1 d h
  refine ⟨c,cp,?_⟩
  filter_upwards [lim,eventually_ge_atTop 2] with N hl hN
  intro a
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have one := Real.one_le_rpow np ha.le
  have small : (N:ℝ)^α ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le np ha1.le
  have cap := upper N a one small
  rw [log_rpow (by linarith)] at cap
  constructor
  · dsimp only
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    linarith
  · dsimp only
    rintro ⟨F,nz,deg,coe,fit⟩
    exact hl a F nz deg coe fit

theorem exponent (pop : Population) {α ε : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (he : 0 < ε) (d h : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    Fits N ((N:ℝ)^α) (2*(N:ℝ)^α) d h a →
    (N:ℝ)^(1-ε) ≤ sievedCard N a ((N:ℝ)^α) (2*(N:ℝ)^α) := by
  obtain ⟨c,cp,hl⟩ := sharp pop ha ha1 d h
  have tiny := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop he).bound cp)
  filter_upwards [hl,tiny,eventually_ge_atTop 2] with N hs small hN
  intro a fit
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have lp : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1<N))
  simp only [Real.norm_of_nonneg lp.le, Real.norm_of_nonneg (rpow_pos_of_pos np ε).le] at small
  have mult := mul_le_mul_of_nonneg_left small (rpow_pos_of_pos np (1-ε)).le
  have id : (N:ℝ)^(1-ε)*(c*(N:ℝ)^ε) = c*N := by
    rw [mul_left_comm,← rpow_add np,sub_add_cancel,rpow_one]
  rw [id] at mult
  exact (mul_le_mul_iff_left₀ lp).mp (mult.trans ((hs a).2 fit))

end Green43AlgebraicDyadicRate

#print axioms Green43AlgebraicDyadicRate.Fits
#print axioms Green43AlgebraicDyadicRate.sharp
#print axioms Green43AlgebraicDyadicRate.exponent
