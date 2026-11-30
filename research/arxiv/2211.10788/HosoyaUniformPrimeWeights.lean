import ThetaNaturalPrimeMeans
import Mathlib.NumberTheory.Chebyshev

/-! Removing logarithmic weights with square-root errors independent of the prime selection. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans Arxiv.«2501.03234».ThetaPrimeDensity
open scoped Classical
noncomputable section

theorem uniform_prime_weights : ∃ K : ℝ, 0≤K ∧ ∀ (P : ℕ→Prop) (X : ℕ), 0<X →
    let C := ((primeSet P X).card:ℝ)*log X
    let W := selectedPsi P (X+1)
    W≤C+K*sqrt X ∧ C≤2*W+((Nat.sqrt X:ℝ)+1)*log X := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro P X xp
  let S := primeSet P X
  let W := selectedPsi P (X+1)
  let T := ∑ p∈S,log p
  have ps := selected_prime_weight_bounds P X
  change T≤W ∧ W-T≤_ at ps
  have member {p : ℕ} (hp : p∈S) := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have mx (p : ℕ) (hp : p∈S) : log p≤log X :=
    log_le_log (by exact_mod_cast (member hp).2.pos) (by exact_mod_cast (member hp).1)
  have sumup := sum_le_sum mx
  have Tcap : T≤(S.card:ℝ)*log X := by simpa [T] using sumup
  have front := (hK (X:ℝ)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (sqrt_nonneg _))
  constructor
  · change W≤(S.card:ℝ)*log X+|K| *sqrt X
    linarith [ps.2]
  · let B := S.filter (fun p => p≤Nat.sqrt X)
    have sub : B⊆range (Nat.sqrt X+1) := fun p h => mem_range.mpr (by have := (mem_filter.mp h).2;omega)
    have sz : B.card≤Nat.sqrt X+1 := (card_le_card sub).trans_eq (card_range _)
    have logX : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast xp)
    have point (p : ℕ) (hp : p∈S) :
        log X≤2*log p+(if p≤Nat.sqrt X then log X else 0) := by
      by_cases h : p≤Nat.sqrt X
      · rw [if_pos h]
        linarith [log_nonneg (by exact_mod_cast (member hp).2.pos : (1:ℝ)≤p)]
      · rw [if_neg h,add_zero]
        have hsq := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge h)
        have e := log_le_log (by exact_mod_cast xp : (0:ℝ)<X) (by exact_mod_cast hsq.le : (X:ℝ)≤(p:ℝ)^2)
        rwa [log_pow,Nat.cast_ofNat] at e
    have total := sum_le_sum point
    rw [sum_add_distrib,←Finset.mul_sum,←sum_filter] at total
    change (∑ _∈S,log (X:ℝ))≤2*T+∑ _∈B,log (X:ℝ) at total
    simp only [sum_const,nsmul_eq_mul] at total
    have bound := mul_le_mul_of_nonneg_right (by exact_mod_cast sz : (B.card:ℝ)≤(Nat.sqrt X:ℝ)+1) logX
    change (S.card:ℝ)*log X≤2*W+_
    linarith [ps.1]

#print axioms uniform_prime_weights
end
end Arxiv.«2211.10788».PrimeRotation
