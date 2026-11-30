import Erdos478PolynomialRelationCertificate
import Mathlib.Algebra.MvPolynomial.Eval

/-! A positive norm product excludes simultaneous modular zeros of any integral polynomial in the endpoint roots. -/
namespace Erdos478.SparseCoordinates
open Polynomial NumberField Ideal Finset LocalWitness MultiplicativeErasures
open scoped Classical
noncomputable section

def integerEval {R : Type*} [CommRing R] {ι : Type*} (P : MvPolynomial ι ℤ) (z : ι → R) : R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) z P

theorem map_integerEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type*} (P : MvPolynomial ι ℤ) (z : ι → R) :
    f (integerEval P z)=integerEval P (fun i => f (z i)) := by
  simp only [integerEval,MvPolynomial.map_eval₂Hom]
  rw [show f.comp (Int.castRingHom R)=Int.castRingHom S from Subsingleton.elim _ _]

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (f : Fin n → ℤ[X])

def polynomialCertificate (P : MvPolynomial (Fin n) ℤ) : ℕ :=
  ∏ z : IntegralTuple K f,(Algebra.norm ℤ (integerEval P (fun i => (z i).val))).natAbs

theorem polynomial_certificate_pos (P : MvPolynomial (Fin n) ℤ)
    (good : ∀ z : IntegralTuple K f,integerEval P (fun i => (z i).val)≠0) :
    0<polynomialCertificate K f P :=
  prod_pos fun z _ => Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (good z))

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem polynomial_certificate_dvd {p : ℕ} [Fact p.Prime] (mon : ∀ i,(f i).Monic)
    (sep : ∀ i,((f i).map (Int.castRingHom K)).Separable)
    (sp : ∀ i,((f i).map (Int.castRingHom K)).Splits) (y : Fin n → ZMod p)
    (roots : ∀ i,((f i).map (Int.castRingHom (ZMod p))).IsRoot (y i))
    (P : MvPolynomial (Fin n) ℤ) (eq : integerEval P y=0) : p∣polynomialCertificate K f P := by
  let I : Ideal ℤ := span {(p:ℤ)}
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,hJ,hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) I
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver (span {(p:ℤ)}) := ⟨hcomp.symm⟩
  choose z hz using fun i => lift_modular_root J (f i) (mon i) (sep i) (sp i) (roots i)
  have red := congrArg (residueEmbedding J) eq
  simp only [map_integerEval,map_zero] at red
  have zero : Ideal.Quotient.mk J (integerEval P (fun i => (z i).val))=0 := by
    simpa only [map_integerEval,hz] using red
  exact (prime_dvd_norm J zero).trans (dvd_prod_of_mem (fun w : IntegralTuple K f =>
    (Algebra.norm ℤ (integerEval P (fun i => (w i).val))).natAbs) (mem_univ z))

#print axioms map_integerEval
#print axioms polynomial_certificate_pos
#print axioms polynomial_certificate_dvd
end
end Erdos478.SparseCoordinates
