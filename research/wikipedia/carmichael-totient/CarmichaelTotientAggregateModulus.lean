import CarmichaelTotientPrimePowerDensity
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # A common divisor of typical totients exceeding every fixed log power -/

open Finset Real Filter
namespace CarmichaelTotient.LocalMultiplicities

theorem finite_weight (B : ℝ) : ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime) ∧
    B ≤ ∑ p ∈ T, log (p:ℝ)/(4*p) := by
  classical
  obtain ⟨P,hP⟩ : ∃ P : Finset Nat.Primes, 8*B < ∑ p ∈ P, 1/((p:ℕ):ℝ) := by
    by_contra! bounded
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p ↦ by positivity) bounded)
  let emb : Nat.Primes ↪ ℕ := Function.Embedding.subtype _
  refine ⟨P.map emb,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact q.property
  · rw [sum_map]
    have loc (p : Nat.Primes) : 1/((p:ℕ):ℝ) ≤ 8*(log ((p:ℕ):ℝ)/(4*(p:ℝ))) := by
      have two : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.property.two_le
      have ps : (0:ℝ) < p := by linarith
      have l := log_le_log (by norm_num : (0:ℝ)<2) two
      field_simp
      nlinarith only [l,log_two_gt_d9]
    have inc := sum_le_sum (s:=P) (fun p _ ↦ loc p)
    rw [←mul_sum] at inc
    change B ≤ ∑ p ∈ P, log ((p:ℕ):ℝ)/(4*(p:ℝ))
    linarith only [hP,inc]

theorem logarithm_modulus (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime) (H : ℕ) :
    log (log H)*(∑ p ∈ T, log (p:ℝ)/(4*p)) - (∑ p ∈ T, log (p:ℝ)) ≤
      log ((modulus T (level · H):ℕ):ℝ) := by
  have pos (p : ℕ) (hp : p ∈ T) : (0:ℝ)<p := by exact_mod_cast (pr p hp).pos
  unfold modulus
  rw [Nat.cast_prod,log_prod (fun p hp ↦ by exact_mod_cast (pow_ne_zero _ (pr p hp).ne_zero))]
  simp only [Nat.cast_pow,log_pow,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have ln : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast (pr p hp).one_le)
  have r := Nat.lt_floor_add_one (log (log H)/(4*p))
  change log (log H)/(4*p) < (level p H:ℝ)+1 at r
  have b := mul_le_mul_of_nonneg_right r.le ln
  calc
    _ = (log (log H)/(4*p))*log (p:ℝ)-log p := by ring
    _ ≤ _ := by linarith only [b]

theorem large_modulus (B : ℝ) : ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime) ∧
    ∀ᶠ H : ℕ in atTop, (log (H:ℝ))^B ≤ (modulus T (level · H):ℝ) := by
  obtain ⟨T,pr,heavy⟩ := finite_weight (B+1)
  refine ⟨T,pr,?_⟩
  filter_upwards [loglog_growth.eventually_ge_atTop (∑ p ∈ T, log (p:ℝ)),
    loglog_growth.eventually_ge_atTop 0,eventually_ge_atTop (2:ℕ)] with H loss un large
  have lpos : 0 < log (H:ℝ) := log_pos (by exact_mod_cast (show 1<H by omega))
  have dp : (0:ℝ) < modulus T (level · H) := by
    exact_mod_cast prod_pos (fun p hp ↦ pow_pos (pr p hp).pos _)
  apply (log_le_log_iff (rpow_pos_of_pos lpos _) dp).mp
  rw [log_rpow lpos]
  have b := logarithm_modulus T pr H
  have w := mul_le_mul_of_nonneg_left heavy un
  linarith only [b,w,loss]

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.finite_weight
#print axioms CarmichaelTotient.LocalMultiplicities.logarithm_modulus
#print axioms CarmichaelTotient.LocalMultiplicities.large_modulus
