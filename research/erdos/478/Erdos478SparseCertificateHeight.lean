import Erdos478SymbolicMomentWitness
import Erdos478MomentDeterminantHeight

/-! Uniform bit bounds for the integer certificate, with all sparse coefficients eliminated. -/
namespace Erdos478.SparseCoordinates
open Finset NumberField Polynomial MultiplicativeErasures LocalWitness
open scoped Classical
noncomputable section

theorem norm_witness_bits {K : Type*} [Field K] [NumberField K] {s t : ℕ}
    (e : Fin t → ℕ) (z : Fin (t*s) → 𝓞 K) : ∃ C : ℕ,∀ B (a : Fin t → Fin s → ℤ),
      (∀ i j,(a i j).natAbs≤B) →
      (Algebra.norm ℤ (integerEval (witnessPolynomial e a) z)).natAbs≤2^(C*(B+1)) := by
  let φ := algebraMap (𝓞 K) K
  let D := Module.finrank ℚ K
  obtain ⟨C,cap⟩ := determinant_house_bits e (endpointRows fun i => φ (z i))
  refine ⟨C*D,fun B a ha => ?_⟩
  have h : house (φ (integerEval (witnessPolynomial e a) z))≤(2:ℝ)^(C*(B+1)) := by
    rw [map_integerEval,eval_witnessPolynomial]
    exact cap B a ha
  have v := (norm_natAbs_le_house (z:=integerEval (witnessPolynomial e a) z)).trans
    (pow_le_pow_left₀ (house_nonneg _) h D)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rwa [←pow_mul,Nat.mul_right_comm C (B+1)] at v

theorem witness_certificate_bits (K : Type*) [Field K] [NumberField K] {s t : ℕ}
    (e : Fin t → ℕ) (f : Fin (t*s) → ℤ[X]) : ∃ C : ℕ,∀ B (a : Fin t → Fin s → ℤ),
      (∀ i j,(a i j).natAbs≤B) →
      polynomialCertificate K f (witnessPolynomial e a)≤2^(C*(B+1)) := by
  choose c h using fun z : IntegralTuple K f => norm_witness_bits e (fun i => (z i).val)
  refine ⟨∑ z,c z,fun B a ha => ?_⟩
  unfold polynomialCertificate
  calc
    _≤∏ z : IntegralTuple K f,2^(c z*(B+1)) := prod_le_prod' fun z _ => h z B a ha
    _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul]

#print axioms norm_witness_bits
#print axioms witness_certificate_bits
end
end Erdos478.SparseCoordinates
