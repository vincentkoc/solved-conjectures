import BetrothedFiniteDensity
import Green33PrimeDensitySieve

/-! A density bound for integers avoiding a finite set of prime factors. -/
namespace BetrothedNumbers.ParitySieve

open Finset Filter
open Green33OrderSieve

theorem avoid_bound (S : Finset ℕ) (pr : ∀ p∈S,p.Prime) {δ : ℝ}
    (pos : 0 < δ) (thin : ((period S).totient:ℝ) ≤ δ*period S) :
    ∀ᶠ N : ℕ in atTop, ((sample (fun n => ∀ p∈S,¬ p∣n) N).card:ℝ) ≤ 2*δ*N := by
  classical
  let P := period S
  have hP : 0<P := prod_pos (fun p hp => (pr p hp).pos)
  filter_upwards [eventually_ge_atTop P] with N large
  have raw := @shifted_count P N 0 hP (fun n => ∀ p∈S,¬ p∣n) (fun _ => Classical.propDecidable _) (by
    intro n keep
    simp only [Nat.add_zero]
    exact Nat.coprime_prod_left_iff.mpr fun p hp => (pr p hp).coprime_iff_not_dvd.mpr (keep p hp))
  have raw' : (sample (fun n => ∀ p∈S,¬p∣n) N).card ≤ (N/P+1)*P.totient := by
    simpa [sample] using raw
  have real := Nat.cast_le (α:=ℝ).mpr raw'
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at real
  have div : ((N/P:ℕ):ℝ)*P ≤ N := by exact_mod_cast Nat.div_mul_le_self N P
  have le : (P:ℝ) ≤ N := by exact_mod_cast large
  change (P.totient:ℝ) ≤ δ*P at thin
  calc
    _ ≤ _ := real
    _ ≤ (((N/P:ℕ):ℝ)+1)*(δ*P) := mul_le_mul_of_nonneg_left thin (by positivity)
    _ = δ*(((N/P:ℕ):ℝ)*P+P) := by ring
    _ ≤ δ*((N:ℝ)+N) := mul_le_mul_of_nonneg_left (add_le_add div le) pos.le
    _ = _ := by ring

#print axioms BetrothedNumbers.ParitySieve.avoid_bound

end BetrothedNumbers.ParitySieve
