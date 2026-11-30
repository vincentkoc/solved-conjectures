import Erdos478ReciprocalTupleRows
import Erdos478PolynomialRelationCertificate

/-! Norms over all integral lifts supply a certificate for common pole parameters modulo a prime. -/
namespace Erdos478.ProjectiveErasures
open Polynomial NumberField Ideal Finset LocalWitness MultiplicativeErasures
open scoped Classical
noncomputable section

def tupleResultant {R : Type*} [CommRing R] {s n : ℕ} (a : Fin s → ℤ) (b : Fin n → ℤ)
    (z : Fin (s+n) → R) : R := (leftRow a z).resultant (rightRow b z)

variable (K : Type*) [Field K] [NumberField K] {s n : ℕ} (f : Fin (s+n) → ℤ[X])

def resultantCertificate (a : Fin s → ℤ) (b : Fin n → ℤ) : ℕ :=
  ∏ z : IntegralTuple K f,(Algebra.norm ℤ (tupleResultant a b (fun i => (z i).val))).natAbs

theorem resultant_certificate_positive (a : Fin s → ℤ) (b : Fin n → ℤ)
    (good : ∀ z : IntegralTuple K f,tupleResultant a b (fun i => (z i).val) ≠ 0) :
    0 < resultantCertificate K f a b :=
  prod_pos fun z _ => Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (good z))

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem resultant_certificate_dvd {p : ℕ} [Fact p.Prime] (mon : ∀ i,(f i).Monic)
    (sep : ∀ i,((f i).map (Int.castRingHom K)).Separable)
    (sp : ∀ i,((f i).map (Int.castRingHom K)).Splits) (y : Fin (s+n) → ZMod p)
    (roots : ∀ i,((f i).map (Int.castRingHom (ZMod p))).IsRoot (y i))
    (a : Fin s → ℤ) (b : Fin n → ℤ) (common : CommonParameter a b y)
    (pos : ∀ z : IntegralTuple K f,0 < (leftRow a (fun i => (z i).val)).natDegree) :
    p ∣ resultantCertificate K f a b := by
  let P : Ideal ℤ := span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,hJ,hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver (span {(p:ℤ)}) := ⟨hcomp.symm⟩
  choose z hz using fun i => lift_modular_root J (f i) (mon i) (sep i) (sp i) (roots i)
  obtain ⟨t,h₁,h₂⟩ := map_common_parameter (residueEmbedding J) common
  let v := fun i => (z i).val
  have left : ((leftRow a v).map (Ideal.Quotient.mk J)).eval t=0 := by
    simpa only [v,map_leftRow,hz] using h₁
  have right : ((rightRow b v).map (Ideal.Quotient.mk J)).eval t=0 := by
    simpa only [v,map_rightRow,hz] using h₂
  have zero : Ideal.Quotient.mk J (tupleResultant a b v)=0 :=
    resultant_reduction_of_common_root (Ideal.Quotient.mk J) (leftRow a v) (rightRow b v) (Or.inl (pos z).ne') t left right
  exact (prime_dvd_norm J zero).trans (dvd_prod_of_mem (fun w : IntegralTuple K f =>
    (Algebra.norm ℤ (tupleResultant a b (fun i => (w i).val))).natAbs) (mem_univ z))

#print axioms resultant_certificate_positive
#print axioms resultant_certificate_dvd
end
end Erdos478.ProjectiveErasures
