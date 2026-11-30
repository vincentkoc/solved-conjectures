import QuasiperfectCofactorResidues
import QuasiperfectUniformSupport
import QuasiperfectInverseCubeTail

/-! # Summing admissible cofactors over a union of prime supports -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

/-- Candidate cofactors corresponding to a fixed part e of the square root. -/
def cofactorSet (M e : ℕ) : Finset ℕ :=
  (range (M/e+1)).filter (fun f ↦ σ 1 (e^2) ∣ 2*e^2*f^2+1)

/-- The estimate separates the main term, which decays cubically, from the
one incomplete residue block. -/
theorem cofactor_weight (M e : ℕ) (he : 0 < e) :
    ((cofactorSet M e).card : ℝ) ≤ ((M : ℝ)/e^3+1)*(σ 1 (e^2)).divisors.card := by
  let m := σ 1 (e^2)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have lower : e^2 ≤ m := by
    dsimp [m]; rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  by_cases h : (cofactorSet M e).Nonempty
  · obtain ⟨f,hf⟩ := h
    have hd := (mem_filter.mp hf).2
    have ho : Odd m := Odd.of_dvd_nat (show Odd (2*e^2*f^2+1) from ⟨e^2*f^2,by ring⟩) hd
    have hc := quadratic_interval_count m (2*e^2) (M/e) ho
    have hc' : ((cofactorSet M e).card : ℝ) ≤ (((M/e/m : ℕ) : ℝ)+1)*m.divisors.card := by
      exact_mod_cast hc
    apply hc'.trans
    gcongr
    calc
      ((M/e/m : ℕ) : ℝ) ≤ ((M/e : ℕ) : ℝ)/m := Nat.cast_div_le
      _ ≤ ((M : ℝ)/e)/(e^2) := by
        apply div_le_div₀ (by positivity) Nat.cast_div_le (by positivity) (by exact_mod_cast lower)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; positivity

/-- Admissible factors coming from some divisor d ≤ T^(2k). -/
def carrierSet (T k D : ℕ) : Finset ℕ :=
  (Icc 1 (T^(2*k))).biUnion (fun d ↦
    (Icc D (T^(4*k))).filter (fun e ↦ e.primeFactors ⊆ d.primeFactors))

theorem carrier_count (T k D : ℕ) (hk : 0 < k) (hD : 0 < D)
    (ht : 2^(2^(3*(8*k*k+1))) ≤ T) :
    (carrierSet T k D).card ≤ T^(2*k)*((T+1)*T) := by
  unfold carrierSet
  apply (Finset.card_biUnion_le_card_mul _ _ ((T+1)*T) ?_).trans_eq
  · simp
  · intro d hd
    obtain ⟨hd1,hdy⟩ := mem_Icc.mp hd
    apply le_trans (Finset.card_le_card ?_) (supported_at_scale T k d hk (by omega) hdy ht)
    intro e he
    obtain ⟨he,hs⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp he).1,(mem_Icc.mp he).2⟩,hs⟩

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.cofactor_weight
#print axioms QuasiperfectNumbers.DivisorSpacing.carrier_count
