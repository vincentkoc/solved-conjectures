import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Finite sets of arbitrarily large prime indices with arbitrarily
small reduced-residue proportion. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
noncomputable section

theorem half_reciprocals (C : ℕ) : ∃ T : Finset ℕ, (∀ p∈T, p.Prime ∧ C<p) ∧
    (1:ℝ)/2≤∑ p∈T,1/(p:ℝ) := by
  have known := one_half_le_sum_primes_ge_one_div (C+1)
  refine ⟨_,?_,known⟩
  intro p hp
  obtain ⟨hi,lo⟩ := Finset.mem_sdiff.mp hp
  have prime := Nat.prime_of_mem_primesBelow hi
  refine ⟨prime,?_⟩
  by_contra! le
  exact lo (Nat.mem_primesBelow.mpr ⟨by omega,prime⟩)

theorem many_reciprocals (n C : ℕ) : ∃ S : Finset ℕ, (∀ p∈S, p.Prime ∧ C<p) ∧
    (n:ℝ)/2≤∑ p∈S,1/(p:ℝ) := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,large,total⟩ := ih
    obtain ⟨T,big,more⟩ := half_reciprocals (max C (S.sup id))
    have dis : Disjoint S T := Finset.disjoint_left.mpr (fun _ hx hy => by
      have high := (big _ hy).2
      have low := Finset.le_sup (f:=id) hx
      simp only [id_eq] at low;omega)
    refine ⟨S∪T,?_,?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h|h
      · exact large p h
      · exact ⟨(big _ h).1,(le_max_left ..).trans_lt (big _ h).2⟩
    · rw [Finset.sum_union dis];push_cast;linarith

theorem small_euler_bank (C : ℕ) {ε : ℝ} (ep : 0<ε) : ∃ S : Finset ℕ,
    (∀ p∈S, p.Prime ∧ C<p) ∧ ∏ p∈S,(1-1/(p:ℝ))<ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-2*Real.log ε)
  obtain ⟨S,big,total⟩ := many_reciprocals n C
  refine ⟨S,big,?_⟩
  calc _ ≤ ∏ p∈S,Real.exp (-(1/(p:ℝ))) := Finset.prod_le_prod
            (fun p hp => by have := (big p hp).1.two_le;have : 1≤(p:ℝ) := by exact_mod_cast (by omega : 1≤p)
                            exact sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one this))
            (fun p _ => by linarith [Real.add_one_le_exp (-(1/(p:ℝ)))])
       _ = Real.exp (-(∑ p∈S,1/(p:ℝ))) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
       _ < ε := by rw [←Real.exp_log ep];exact Real.exp_lt_exp.mpr (by linarith)

#print axioms many_reciprocals
#print axioms small_euler_bank
end
end Arxiv.«2211.10788».DeterminantRows
