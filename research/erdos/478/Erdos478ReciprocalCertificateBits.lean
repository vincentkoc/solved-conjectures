import Erdos478SymbolicReciprocalResultant
import Erdos478ReciprocalNormCertificate

/-! The product of the integral resultant norms has linearly bounded bit length. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial NumberField MultiplicativeErasures
noncomputable section

theorem tuple_norm_bits {K : Type*} [Field K] [NumberField K] {s n : ℕ}
    (z : Fin (s+n) → 𝓞 K) : ∃ c : ℕ,∀ B (a : Fin s → ℤ) (b : Fin n → ℤ),
      (∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) →
      (Algebra.norm ℤ (tupleResultant a b z)).natAbs ≤ 2^(c*(B+1)) := by
  let φ := algebraMap (𝓞 K) K
  obtain ⟨C,cap⟩ := resultant_house_bits (fun i => φ (z i))
  let D := Module.finrank ℚ K
  refine ⟨C*D,fun B a b ha hb => ?_⟩
  have h : house (φ (tupleResultant a b z)) ≤ (2:ℝ)^(C*(B+1)) := by
    rw [tupleResultant,map_actual_resultant φ Subtype.val_injective,map_leftRow,map_rightRow]
    exact cap _ _ _ ha hb
  have v := (norm_natAbs_le_house (z:=tupleResultant a b z)).trans
    (pow_le_pow_left₀ (house_nonneg _) h D)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rwa [←pow_mul,Nat.mul_right_comm C (B+1)] at v

theorem resultant_certificate_bits (K : Type*) [Field K] [NumberField K] {s n : ℕ}
    (f : Fin (s+n) → ℤ[X]) : ∃ C : ℕ,∀ B (a : Fin s → ℤ) (b : Fin n → ℤ),
      (∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) →
      resultantCertificate K f a b ≤ 2^(C*(B+1)) := by
  choose c ht using fun z : IntegralTuple K f => tuple_norm_bits (s:=s) (n:=n) (fun i => (z i).val)
  refine ⟨∑ z,c z,fun B a b ha hb => ?_⟩
  unfold resultantCertificate
  calc
    _≤∏ z : IntegralTuple K f,2^(c z*(B+1)) := prod_le_prod' fun z _ => ht z B a b ha hb
    _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul]

#print axioms tuple_norm_bits
#print axioms resultant_certificate_bits
end
end Erdos478.ProjectiveErasures
