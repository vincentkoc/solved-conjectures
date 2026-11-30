import WieferichSquarefreeEuler
import WieferichPrimeLogBudget

/-! The prime detector mass differs from log-log by a bounded amount. -/
namespace WieferichPrime.BaseDensity
open Finset Real

theorem partition_bound {Y : ℕ} (hY : 2 ≤ Y) :
    partition Y.primesLE ≤ 2*(harmonic (Y^4):ℝ) := by
  classical
  let S := Y.primesLE
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have lpos : 0 < log (Y:ℝ) := log_pos (by exact_mod_cast (show 1<Y by omega))
  have zpos : 0 ≤ partition S := by unfold partition; positivity
  have each (T : Finset ℕ) (hT : T ∈ S.powerset) :
      4*log Y * reciprocal T ≤
        4*log Y*(if divisor T ≤ Y^4 then reciprocal T else 0) + reciprocal T*logs T := by
    have rt : 0 ≤ reciprocal T := by unfold reciprocal; positivity
    have tp : ∀ p ∈ T, p.Prime := fun p hp => pr p (mem_powerset.mp hT hp)
    rw [logs_eq tp]
    have pos : 0 < divisor T := prod_pos (fun p hp => (tp p hp).pos)
    by_cases hd : divisor T ≤ Y^4
    · rw [if_pos hd]
      exact le_add_of_nonneg_right (mul_nonneg rt (log_nonneg (by exact_mod_cast pos)))
    · rw [if_neg hd,mul_zero,zero_add,mul_comm (reciprocal T)]
      apply mul_le_mul_of_nonneg_right _ rt
      have hh : (Y:ℝ)^4 ≤ divisor T := by exact_mod_cast (le_of_not_ge hd)
      simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hh
  have summed := sum_le_sum (s:=S.powerset) each
  rw [←mul_sum,←partition_eq,sum_add_distrib,←mul_sum,←sum_filter,weighted_log_identity S pr] at summed
  have small := small_divisors_le_harmonic S pr (Y^4)
  have budget : ∑ p ∈ S, log (p:ℝ)/(p+1) ≤ 2*log Y := by
    refine le_trans (sum_le_sum (g:=fun p : ℕ => log (p:ℝ)/p) (fun p hp => ?_)) (prime_log_budget (by omega))
    have prime := pr p hp
    exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast prime.one_lt.le))
      (by exact_mod_cast prime.pos) (by linarith)
  have b := mul_le_mul_of_nonneg_left budget zpos
  have c := mul_le_mul_of_nonneg_left small (show 0 ≤ 4*log (Y:ℝ) by positivity)
  change partition S ≤ _
  apply le_of_mul_le_mul_left (a := log (Y:ℝ)) _ lpos
  nlinarith only [summed,b,c]

theorem mass_upper {Y : ℕ} (hY : 2 ≤ Y) :
    mass Y.primesLE ≤ log (log Y) + log 12 := by
  let S := Y.primesLE
  have each (p : ℕ) (hp : p ∈ S) : weight p ≤ log (1+(p:ℝ)⁻¹) := by
    have prime := (Nat.mem_primesLE.mp hp).2
    have pos : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    rw [weight_eq prime]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (x:=1+(p:ℝ)⁻¹) (by positivity))
    field_simp
    nlinarith
  have zs : 0 < partition S := Finset.prod_pos (fun p _ => by positivity)
  have hs := sum_le_sum (s:=S) each
  change mass S ≤ _
  calc mass S ≤ log (partition S) := by
         rwa [partition,Real.log_prod (fun (p : ℕ) _ => show 1+(p:ℝ)⁻¹ ≠ 0 by positivity)]
       _ ≤ log (log (Y:ℝ)*12) := by
         apply log_le_log zs
         have h := harmonic_le_one_add_log (Y^4)
         rw [Nat.cast_pow,log_pow] at h
         have h2 := one_sub_inv_le_log_of_pos (x:=2) (by norm_num)
         have hy := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤Y by exact_mod_cast hY)
         norm_num at h2 h
         have part := partition_bound hY
         change partition S ≤ _ at part
         linarith
       _ = _ := Real.log_mul (ne_of_gt (log_pos (by exact_mod_cast (show 1<Y by omega)))) (by norm_num)

#print axioms WieferichPrime.BaseDensity.partition_bound
#print axioms WieferichPrime.BaseDensity.mass_upper
end WieferichPrime.BaseDensity
