import Mathlib

/-! Arbitrarily small coprime density follows from Euler's product and divergence of prime reciprocals. -/
namespace Arxiv.«2211.10788».SparseIndexOrders
open Finset Real
open scoped Classical
noncomputable section

theorem small_totient_ratio {ε : ℝ} (pos : 0<ε) :
    ∃ B : ℕ, 0<B ∧ (B.totient:ℝ)/B<ε := by
  have large (c : ℝ) : ∃ T : Finset Nat.Primes, c<∑ q∈T,1/(q.val:ℝ) := by
    by_contra! cap
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (by intro i;positivity) cap)
  obtain ⟨T,wt⟩ := large (-log ε)
  let e : Nat.Primes ↪ ℕ := ⟨fun q => q.val, fun x y h => Subtype.ext h⟩
  let S := T.map e
  have pr (p : ℕ) (h : p∈S) : p.Prime := by
    obtain ⟨q,_,rfl⟩ := mem_map.mp h
    exact q.2
  let B := ∏ p∈S,p
  have bp : 0<B := prod_pos (fun p h => (pr p h).pos)
  have factors : B.primeFactors=S := Nat.primeFactors_prod pr
  have rat := Nat.totient_eq_mul_prod_factors B
  rw [factors] at rat
  have rr := congrArg (fun r : ℚ => (r:ℝ)) rat
  push_cast at rr
  have pe (p : ℕ) (h : p∈S) : 0≤1-(p:ℝ)⁻¹ := by
    have lo : (1:ℝ)≤p := by exact_mod_cast (pr p h).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ lo)
  have prod : ∏ p∈S,(1-(p:ℝ)⁻¹) ≤ ∏ p∈S,exp (-(p:ℝ)⁻¹) :=
    Finset.prod_le_prod (fun p h => pe p h) (fun p _ => one_sub_le_exp_neg _)
  have mass : ∑ p∈S,(p:ℝ)⁻¹=∑ q∈T,1/(q.val:ℝ) := by
    unfold S
    rw [Finset.sum_map]
    simp only [one_div]
    rfl
  refine ⟨B,bp,?_⟩
  rw [rr,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr bp.ne')]
  apply prod.trans_lt
  rw [←Real.exp_sum,sum_neg_distrib,mass,←Real.exp_log pos]
  apply exp_lt_exp.mpr
  linarith

#print axioms small_totient_ratio
end
end Arxiv.«2211.10788».SparseIndexOrders
