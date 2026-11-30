import HosoyaUniformPrimeWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A cutoff at X^γ removes logarithmic weights with an arbitrarily small relative loss. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real Filter
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans Arxiv.«2501.03234».ThetaPrimeDensity
open scoped Topology Classical
noncomputable section

theorem prime_weight_cut (P : ℕ→Prop) {X : ℕ} (xp : 0<X) {γ : ℝ} (go : γ≤1) :
    γ*((primeSet P X).card*log X) ≤ selectedPsi P (X+1)+((X:ℝ)^γ+1)*log X := by
  let S := primeSet P X
  let V := (X:ℝ)^γ
  let L := log (X:ℝ)
  have xn : 0<(X:ℝ) := by exact_mod_cast xp
  have vn : 0≤V := Real.rpow_nonneg xn.le _
  have ln : 0≤L := log_nonneg (by exact_mod_cast xp)
  have weight := (selected_prime_weight_bounds P X).1
  have member {p : ℕ} (h : p∈S) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  let B := S.filter (fun p : ℕ => (p:ℝ)≤V)
  have sub : B⊆range (⌊V⌋₊+1) := fun p h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp h).2))
  have sz : (B.card:ℝ)≤V+1 := by
    have b := (card_le_card sub).trans_eq (card_range _)
    exact (by exact_mod_cast b : (B.card:ℝ)≤⌊V⌋₊+1).trans (add_le_add (Nat.floor_le vn) (le_refl 1))
  have term (p : ℕ) (hp : p∈S) :
      γ*L ≤ log p+(if (p:ℝ)≤V then L else 0) := by
    by_cases small : (p:ℝ)≤V
    · rw [if_pos small]
      linarith only [log_nonneg (by exact_mod_cast (member hp).pos : (1:ℝ)≤p),
        mul_le_mul_of_nonneg_right go ln]
    · rw [if_neg small,add_zero]
      have le := Real.log_le_log (Real.rpow_pos_of_pos xn γ) (le_of_not_ge small)
      rwa [Real.log_rpow xn] at le
  have total := sum_le_sum term
  rw [sum_add_distrib,←sum_filter] at total
  change (∑ _∈S,γ*L) ≤ (∑ p∈S,log p)+(∑ _∈B,L) at total
  simp only [sum_const,nsmul_eq_mul] at total
  change γ*((S.card:ℝ)*L)≤ selectedPsi P (X+1)+(V+1)*L
  nlinarith only [total,weight,mul_le_mul_of_nonneg_right sz ln]

#print axioms prime_weight_cut
end
end Arxiv.«2211.10788».PrimeRotation
