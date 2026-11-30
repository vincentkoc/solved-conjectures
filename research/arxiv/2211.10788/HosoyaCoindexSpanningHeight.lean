import HosoyaCoindexArchimedeanDiscriminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A small spanning family of algebraic integers controls the logarithmic root discriminant. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Finset Module NumberField
open scoped NumberField Classical
noncomputable section

private theorem factorial_bound (n : ℕ) : n.factorial≤n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

theorem integral_span_height {K : Type*} [Field K] [NumberField K] (S : Set K)
    (span : Submodule.span ℚ S=⊤) (int : ∀ x∈S,IsIntegral ℤ x)
    {C : ℝ} (height : ∀ (σ : K →ₐ[ℚ] ℂ) (x : K), x∈S → ‖σ x‖≤C) (cp : 0≤C) :
    let N := Module.finrank ℚ K
    |(NumberField.discr K : ℝ)| ≤ ((N:ℝ)*C)^(2*N) := by
  classical
  let b := Basis.ofSpan (K:=ℚ) span.ge
  letI := FiniteDimensional.fintypeBasisIndex b
  have mem (i) : b i∈S := Basis.ofSpan_subset span.ge (Set.mem_range_self i)
  have bound := integral_basis_height b (fun i => int _ (mem i)) (fun σ i => height σ _ (mem i))
  rw [←Module.finrank_eq_card_basis b] at bound
  let N := Module.finrank ℚ K
  have fac : (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast factorial_bound N
  calc |(NumberField.discr K : ℝ)| ≤ ((N.factorial:ℝ)*C^N)^2 := bound
       _ ≤ (((N:ℝ)^N)*C^N)^2 :=
         pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg cp _))
           (mul_le_mul_of_nonneg_right fac (pow_nonneg cp _)) _
       _ = ((N:ℝ)*C)^(2*N) := by rw [←mul_pow,←pow_mul,Nat.mul_comm N 2]

theorem log_discriminant_bound {K : Type*} [Field K] [NumberField K] {N : ℕ}
    (hn : 0<N) {C : ℝ} (_cp : 0<C)
    (bound : |(NumberField.discr K : ℝ)| ≤ ((N:ℝ)*C)^(2*N)) :
    Real.log |(NumberField.discr K : ℝ)| / N ≤ 2*Real.log ((N:ℝ)*C) := by
  have nz : (NumberField.discr K:ℝ)≠0 := by exact_mod_cast NumberField.discr_ne_zero K
  have log := Real.log_le_log (abs_pos.mpr nz) bound
  rw [Real.log_pow] at log
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  push_cast at log
  linarith

#print axioms integral_span_height
#print axioms log_discriminant_bound
end
end Arxiv.«2211.10788».CoindexDiscriminants
