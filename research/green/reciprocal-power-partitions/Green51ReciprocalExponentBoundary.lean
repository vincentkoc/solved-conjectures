import Green51ReciprocalPowerOrbit
import Mathlib.FieldTheory.Finite.Trace

/-! # Exact boundary examples at square-root and linear exponent growth -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem half_frobenius {t : ℕ} (size : Fintype.card K = 2^t*2^t) (x : K) :
    (x⁻¹^(2^t+1))^(2^t) = x⁻¹^(2^t+1) := by
  rw [←pow_mul, Nat.add_mul, Nat.one_mul, pow_add, ←size, FiniteField.pow_card, pow_succ, mul_comm]

theorem trace_of_fixed_half {t : ℕ} (dim : Module.finrank F K=t+t) {y : K}
    (fixed : y^(2^t)=y) : Algebra.trace F K y=0 := by
  apply (FaithfulSMul.algebraMap_injective F K)
  rw [map_zero,FiniteField.algebraMap_trace_eq_sum_pow,dim,sum_range_add]
  have size : Nat.card F=2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  simp_rw [size,pow_add (2:ℕ),pow_mul,fixed]
  exact CharTwo.add_self_eq_zero _

theorem norm_exponent_zero {t : ℕ} (dim : Module.finrank F K=t+t) (x : K) :
    Algebra.trace F K (x⁻¹^(2^t+1))=0 := by
  apply trace_of_fixed_half dim
  apply half_frobenius
  rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card,pow_add]

theorem inverse_large_exponent (size : 3 ≤ Fintype.card K) (x : K) :
    x⁻¹^(Fintype.card K-2)=x := by
  by_cases zero : x=0
  · rw [zero,inv_zero,zero_pow (by omega)]
  · have eq := FiniteField.pow_card_sub_one_eq_one x⁻¹ (inv_ne_zero zero)
    rw [show Fintype.card K-1 = Fintype.card K-2+1 by omega,pow_succ] at eq
    calc _ = (x⁻¹^(Fintype.card K-2)*x⁻¹)*x := by rw [mul_assoc,inv_mul_cancel₀ zero,mul_one]
         _ = x := by rw [eq,one_mul]

theorem coprime_large_exponent {q : ℕ} (size : 2 ≤ q) : (q-2).Coprime (q-1) := by
  rw [show q-1=q-2+1 by omega]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.half_frobenius
#print axioms Green51ReciprocalPowers.trace_of_fixed_half
#print axioms Green51ReciprocalPowers.norm_exponent_zero
#print axioms Green51ReciprocalPowers.inverse_large_exponent
#print axioms Green51ReciprocalPowers.coprime_large_exponent
