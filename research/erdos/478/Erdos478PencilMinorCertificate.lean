import Erdos478QuadraticPencilMinor
import Erdos478PolynomialRelationCertificate

/-! An integer norm certificate for simultaneous relations on two rows of roots. -/
namespace Erdos478.QuadraticPencils
open Polynomial NumberField Ideal Finset LocalWitness MultiplicativeErasures
open scoped Classical
noncomputable section

def tupleMinor {R : Type*} [CommRing R] {s t : ℕ} (a : Fin s → ℤ) (b : Fin t → ℤ)
    (z : Fin (s+t) → R) : R := pencilMinor a b (fun i => z (i.castAdd t)) (fun j => z (j.natAdd s))

theorem map_tupleMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {s t : ℕ} (a : Fin s → ℤ) (b : Fin t → ℤ) (z : Fin (s+t) → R) :
    f (tupleMinor a b z)=tupleMinor a b (fun i => f (z i)) := map_pencil_minor ..

variable (K : Type*) [Field K] [NumberField K] {s t : ℕ} (f : Fin (s+t) → ℤ[X])

def minorCertificate (a : Fin s → ℤ) (b : Fin t → ℤ) : ℕ :=
  ∏ z : IntegralTuple K f,(Algebra.norm ℤ (tupleMinor a b (fun i => (z i).val))).natAbs

theorem minor_certificate_positive (a : Fin s → ℤ) (b : Fin t → ℤ)
    (good : ∀ z : IntegralTuple K f,tupleMinor a b (fun i => (z i).val)≠0) :
    0<minorCertificate K f a b :=
  prod_pos fun z _ => Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (good z))

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem minor_certificate_dvd {p : ℕ} [Fact p.Prime] (mon : ∀ i,(f i).Monic)
    (sep : ∀ i,((f i).map (Int.castRingHom K)).Separable)
    (sp : ∀ i,((f i).map (Int.castRingHom K)).Splits) (y : Fin (s+t) → ZMod p)
    (roots : ∀ i,((f i).map (Int.castRingHom (ZMod p))).IsRoot (y i))
    (a : Fin s → ℤ) (b : Fin t → ℤ) (eq : tupleMinor a b y=0) : p∣minorCertificate K f a b := by
  let P : Ideal ℤ := span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,hJ,hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver (span {(p:ℤ)}) := ⟨hcomp.symm⟩
  choose z hz using fun i => lift_modular_root J (f i) (mon i) (sep i) (sp i) (roots i)
  have red := congrArg (residueEmbedding J) eq
  simp only [map_tupleMinor,map_zero] at red
  have zero : Ideal.Quotient.mk J (tupleMinor a b (fun i => (z i).val))=0 := by
    simpa only [map_tupleMinor,hz] using red
  exact (prime_dvd_norm J zero).trans (dvd_prod_of_mem (fun w : IntegralTuple K f =>
    (Algebra.norm ℤ (tupleMinor a b (fun i => (w i).val))).natAbs) (mem_univ z))

#print axioms map_tupleMinor
#print axioms minor_certificate_positive
#print axioms minor_certificate_dvd
end
end Erdos478.QuadraticPencils
