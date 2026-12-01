import WallLucasWindowCounts
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform separation of ordinary and Wall–Sun–Sun primes by translated index frequencies. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Filter Arxiv.«2211.10788»
open scoped Topology

theorem rank_log_lower (p : ℕ) [Fact p.Prime] : Nat.log 2 p ≤ fibonacciStepRank p 1 := by
  let z := fibonacciStepRank p 1
  have zp : 0 < z := by
    unfold z fibonacciStepRank
    generalize_proofs h
    exact (Nat.find_spec h).1
  have hit : p ∣ Nat.fib z := by simpa using (fibonacciStepRank_dvd_iff p 1 z).mp (dvd_refl z)
  have fb (k : ℕ) : Nat.fib k ≤ 2 ^ k := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k h₀ h₁ => rw [Nat.fib_add_two, pow_succ 2 (k + 1), pow_succ 2 k] at *; omega
  have bd := (Nat.le_of_dvd (Nat.fib_pos.mpr zp) hit).trans (fb z)
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) bd

theorem floorDifference_le (A H : ℕ) {d : ℕ} (hd : 0 < d) :
    floorDifference A H d ≤ H / d + 1 := by
  unfold floorDifference
  rw [Nat.add_div hd]
  rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  split <;> omega

noncomputable def specialIndicator (p : ℕ) : ℝ := by
  classical
  exact if IsWallSunSunPrime p then 1 else 0

theorem frequency_error {p : ℕ} [Fact p.Prime] (ho : Odd p) (A : ℕ) {H : ℕ} (hH : 0 < H) :
    |((hits p A H).card : ℝ) / H - specialIndicator p| ≤
      (p : ℝ)⁻¹ + (Nat.log 2 p : ℝ)⁻¹ + 2 / H := by
  have hp : p.Prime := Fact.out
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have Hpos : (0 : ℝ) < H := by exact_mod_cast hH
  have lg : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
  have lgp : (0 : ℝ) < Nat.log 2 p := by exact_mod_cast (show 0 < Nat.log 2 p by omega)
  by_cases hw : IsWallSunSunPrime p
  · simp [card_hits_special hw ho, specialIndicator, hw, Hpos.ne']
    positivity
  · let z := fibonacciStepRank p 1
    have zlo : Nat.log 2 p ≤ z := rank_log_lower p
    have hc := card_hits_ordinary ho hw A H
    change (hits p A H).card + _ = floorDifference A H p + floorDifference A H z at hc
    have h₁ := floorDifference_le A H hp.pos
    have h₂ := floorDifference_le A H (by omega : 0 < z)
    have zm := Nat.div_le_div_left (a := H) zlo (by omega : 0 < Nat.log 2 p)
    have bound : (hits p A H).card ≤ H / p + H / Nat.log 2 p + 2 := by omega
    have quot (b : ℕ) (hb : (0 : ℝ) < b) : ((H / b : ℕ) : ℝ) ≤ H / b := by
      apply (le_div_iff₀ hb).mpr
      exact_mod_cast Nat.div_mul_le_self H b
    have realBound : ((hits p A H).card : ℝ) ≤ ((H / p : ℕ) : ℝ) + ((H / Nat.log 2 p : ℕ) : ℝ) + 2 := by
      exact_mod_cast bound
    simp only [specialIndicator, if_neg hw, sub_zero, abs_of_nonneg (by positivity : (0:ℝ) ≤ (hits p A H).card / (H:ℝ))]
    apply (div_le_iff₀ Hpos).mpr
    have eq : ((p : ℝ)⁻¹ + (Nat.log 2 p : ℝ)⁻¹ + 2 / H) * H =
        H / (p : ℝ) + H / (Nat.log 2 p : ℝ) + 2 := by field_simp
    rw [eq]
    linarith only [realBound, quot p pp, quot _ lgp]

theorem original_frequency (P A H : ℕ → ℕ) (pr : ∀ᶠ n in atTop, (P n).Prime ∧ Odd (P n))
    (large : Tendsto P atTop atTop) (wide : Tendsto H atTop atTop) :
    Tendsto (fun n => |((hits (P n) (A n) (H n)).card : ℝ) / H n - specialIndicator (P n)|)
      atTop (𝓝 0) := by
  have logs : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2 ^ b)] with x hx
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hx
  have inv (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun n => (f n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hf)
  have a := (inv P large).add (inv _ (logs.comp large))
  have bound : Tendsto (fun n => (P n : ℝ)⁻¹ + (Nat.log 2 (P n) : ℝ)⁻¹ + 2 / H n)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using a.add ((inv H wide).const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ bound
  filter_upwards [pr, wide.eventually (eventually_ge_atTop 1)] with n h hn
  let : Fact (P n).Prime := ⟨h.1⟩
  exact frequency_error h.2 (A n) hn

#print axioms WallSunSun.TraceCounts.original_frequency
#print axioms WallSunSun.TraceCounts.rank_log_lower
#print axioms WallSunSun.TraceCounts.floorDifference_le
#print axioms WallSunSun.TraceCounts.frequency_error

end WallSunSun.TraceCounts
