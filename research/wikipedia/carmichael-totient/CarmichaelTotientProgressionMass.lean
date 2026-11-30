import CarmichaelTotientExceptionalPrimes
import FeitThompsonProgressionMertens
import FeitThompsonPolynomialCutoff

/-! # Reciprocal mass of selected prime divisors in a fixed progression -/

open Finset Real Filter
open FeitThompsonPrimeConjecture.PrimeRows (discounted progression_mertens_lower cutoff cutoff_bounds)
namespace CarmichaelTotient.LocalMultiplicities

def progression (p z : ℕ) : Finset ℕ := (range (z+1)).filter (fun q ↦ q.Prime ∧ p ∣ q-1)

theorem progression_mass (p z : ℕ) :
    mass (progression p z) = discounted {n : ℕ | (n:ZMod p)=1} z 0 := by
  classical
  unfold mass progression discounted
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases prime : q.Prime
  · have cl : (q:ZMod p)=1 ↔ p ∣ q-1 := by
      rw [←Nat.cast_one,ZMod.natCast_eq_natCast_iff]
      exact ⟨fun h ↦ (Nat.modEq_iff_dvd' prime.one_le).mp h.symm,
        fun h ↦ ((Nat.modEq_iff_dvd' prime.one_le).mpr h).symm⟩
    simp [prime,cl,rpow_neg (Nat.cast_nonneg q)]
  · simp [prime]

theorem loglog_growth : Tendsto (fun H : ℕ ↦ log (log H)) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

theorem progression_supply {p : ℕ} (hp : p.Prime) :
    ∀ᶠ H : ℕ in atTop, let S := progression p (cutoff 1 H)
      1 ≤ mass S ∧ log (log H) ≤ 2*(p:ℝ)*mass S ∧ (S.card:ℝ)^2 ≤ 4*H := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B,bn,lb⟩ := progression_mertens_lower (1:ZMod p) isUnit_one
  let C := (p:ℝ)*B + log 32
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  filter_upwards [cutoff_bounds (p:=1) (by decide),loglog_growth.eventually_ge_atTop
    (2*C+2*p),eventually_ge_atTop (3:ℕ)] with H h big hH
  let z := cutoff 1 H
  obtain ⟨large,maxpow,low,logH,_⟩ := h
  change 1 ≤ mass (progression p z) ∧ _ ∧ _
  have hh : 0 < log (H:ℝ) := log_pos (by exact_mod_cast (show 1<H by omega))
  have zz : 0 < log (z:ℝ) := lt_of_lt_of_le zero_lt_one low
  have lg : log (H:ℝ) ≤ 32*log (z:ℝ) := by simpa [z] using logH
  have upper := log_le_log hh lg
  rw [log_mul (by norm_num) zz.ne'] at upper
  have lo := lb z low
  rw [←progression_mass,Nat.totient_prime hp] at lo
  have tp : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have mult := mul_le_mul_of_nonneg_left lo tp.le
  rw [mul_sub,←mul_assoc,mul_inv_cancel₀ tp.ne',one_mul] at mult
  have mn : 0 ≤ mass (progression p z) := by unfold mass; positivity
  have small : ((p-1:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have estimate : log (log H) ≤ (p:ℝ)*mass (progression p z)+C := by
    dsimp only [C]
    nlinarith only [upper,mult,mul_le_mul_of_nonneg_right small mn,
      mul_le_mul_of_nonneg_right small bn]
  have cn : 0 ≤ C := by dsimp only [C]; positivity
  change 2*C+2*p ≤ log (log H) at big
  refine ⟨?_,by linarith only [estimate,big,pp.le],?_⟩
  · by_contra! less
    nlinarith only [estimate,big,cn,mul_lt_mul_of_pos_left less pp]
  · have limit : (progression p z).card ≤ z+1 :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have max16 : z^16 ≤ H := by simpa [z,←pow_mul] using maxpow
    have sq : z^2 ≤ H := (Nat.pow_le_pow_right (by omega : 0<z) (by decide : 2≤16)).trans max16
    have a : ((progression p z).card:ℝ) ≤ 2*(z:ℝ) := by exact_mod_cast (show (progression p z).card ≤ 2*z by omega)
    have b : (z:ℝ)^2 ≤ H := by exact_mod_cast sq
    calc
      _ ≤ (2*(z:ℝ))^2 := by gcongr
      _ ≤ _ := by linarith only [b]

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.progression_mass
#print axioms CarmichaelTotient.LocalMultiplicities.loglog_growth
#print axioms CarmichaelTotient.LocalMultiplicities.progression_supply
