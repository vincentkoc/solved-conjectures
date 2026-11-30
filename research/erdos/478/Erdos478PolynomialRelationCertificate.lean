import Erdos478BoundedPolynomialCoordinates
import Erdos478SeparatedWordObstruction

/-! One norm certificate detects an additive relation or a power-word relation after polynomial evaluation. -/
namespace Erdos478.PolynomialErasures
open Polynomial NumberField Ideal Finset LocalWitness MultiplicativeErasures
open scoped Classical
noncomputable section

def relationValue {R : Type*} [CommRing R] {s : ℕ} (word : Bool) (a : Fin s → ℤ) (x : Fin s → R) : R :=
  if word then (∏ i,x i^(MultiplicativeErasures.posPart a i))-(∏ i,x i^(MultiplicativeErasures.negPart a i)) else ∑ i,(a i:R)*x i

theorem map_relationValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {s : ℕ} (word : Bool) (a : Fin s → ℤ) (x : Fin s → R) :
    φ (relationValue word a x)=relationValue word a (fun i => φ (x i)) := by
  cases word <;> simp [relationValue]

variable (K : Type*) [Field K] [NumberField K] {s d : ℕ} (f : Fin s → ℤ[X])

def coordinateCertificate (word : Bool) (c : Fin (d+1) → ℤ) (a : Fin s → ℤ) : ℕ :=
  ∏ z : IntegralTuple K f,(Algebra.norm ℤ
    (relationValue word a (fun i => coordinateValue c (z i).val))).natAbs

theorem coordinate_certificate_positive (word : Bool) (c : Fin (d+1) → ℤ) (a : Fin s → ℤ)
    (good : ∀ z : IntegralTuple K f,relationValue word a (fun i => coordinateValue c (z i).val)≠0) :
    0<coordinateCertificate K f word c a :=
  prod_pos fun z _ => Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (good z))

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem coordinate_certificate_dvd {p : ℕ} [Fact p.Prime] (mon : ∀ i,(f i).Monic)
    (sep : ∀ i,((f i).map (Int.castRingHom K)).Separable)
    (sp : ∀ i,((f i).map (Int.castRingHom K)).Splits) (y : Fin s → ZMod p)
    (roots : ∀ i,((f i).map (Int.castRingHom (ZMod p))).IsRoot (y i))
    (word : Bool) (c : Fin (d+1) → ℤ) (a : Fin s → ℤ)
    (eq : relationValue word a (fun i => coordinateValue c (y i))=0) :
    p∣coordinateCertificate K f word c a := by
  let P : Ideal ℤ := span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,hJ,hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver (span {(p:ℤ)}) := ⟨hcomp.symm⟩
  choose z hz using fun i => lift_modular_root J (f i) (mon i) (sep i) (sp i) (roots i)
  have red := congrArg (residueEmbedding J) eq
  simp only [map_relationValue,map_coordinateValue,map_zero] at red
  have zero : Ideal.Quotient.mk J (relationValue word a (fun i => coordinateValue c (z i).val))=0 := by
    simpa only [map_relationValue,map_coordinateValue,hz] using red
  exact (prime_dvd_norm J zero).trans (dvd_prod_of_mem (fun w : IntegralTuple K f => (Algebra.norm ℤ
    (relationValue word a (fun i => coordinateValue c (w i).val))).natAbs) (mem_univ z))

#print axioms relationValue
#print axioms map_relationValue
#print axioms coordinateCertificate
#print axioms coordinate_certificate_positive
#print axioms coordinate_certificate_dvd
end
end Erdos478.PolynomialErasures
