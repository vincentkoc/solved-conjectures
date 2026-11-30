import Erdos478MultiplicativePrimeLift
import Erdos478MultiplicativeNormHeight

/-! The product of the absolute norms over all integral root choices
certifies every modular power relation, with uniform exponential height. -/
namespace Erdos478.MultiplicativeErasures
open Polynomial NumberField Ideal Finset LocalWitness
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {s : ℕ} (f : Fin s → ℤ[X])

abbrev IntegralTuple := (i : Fin s) → Roots ((f i).map (Int.castRingHom (𝓞 K)))

def wordCertificate (u v : Fin s → ℕ) : ℕ :=
  ∏ z : IntegralTuple K f,(Algebra.norm ℤ
    (powerWord (fun i => (z i).val) u-powerWord (fun i => (z i).val) v)).natAbs

theorem certificate_positive {u v : Fin s → ℕ} (free : ∀ z : IntegralTuple K f,
    powerWord (fun i => (z i).val) u≠powerWord (fun i => (z i).val) v) :
    0<wordCertificate K f u v :=
  prod_pos fun z _ => Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr (free z)))

theorem certificate_height : ∃ C : ℕ, 0<C ∧ ∀ B (u v : Fin s → ℕ),
    (∀ i,u i≤B) → (∀ i,v i≤B) → wordCertificate K f u v≤C^(B+1) := by
  choose c pos bound using fun z : IntegralTuple K f => power_word_height (fun i => (z i).val)
  refine ⟨∏ z,c z,prod_pos (fun z _ => pos z),?_⟩
  intro B u v hu hv
  unfold wordCertificate
  rw [←Finset.prod_pow]
  exact prod_le_prod' (fun z _ => bound z B u v hu hv)

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem certificate_dvd {p : ℕ} [Fact p.Prime] (mon : ∀ i,(f i).Monic)
    (sep : ∀ i,((f i).map (Int.castRingHom K)).Separable)
    (sp : ∀ i,((f i).map (Int.castRingHom K)).Splits) (y : Fin s → ZMod p)
    (roots : ∀ i,((f i).map (Int.castRingHom (ZMod p))).IsRoot (y i))
    (u v : Fin s → ℕ) (eq : (∏ i,(y i)^(u i))=∏ i,(y i)^(v i)) :
    p∣wordCertificate K f u v := by
  let P : Ideal ℤ := span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,hJ,hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver (span {(p:ℤ)}) := ⟨hcomp.symm⟩
  choose z hz using fun i => lift_modular_root J (f i) (mon i) (sep i) (sp i) (roots i)
  have red (a : Fin s → ℕ) : Ideal.Quotient.mk J (powerWord (fun i => (z i).val) a)=
      residueEmbedding J (∏ i,(y i)^(a i)) := by simp only [powerWord,map_prod,map_pow,hz]
  have zero : Ideal.Quotient.mk J
      (powerWord (fun i => (z i).val) u-powerWord (fun i => (z i).val) v)=0 := by
    rw [map_sub,red,red,eq,sub_self]
  exact (prime_dvd_norm J zero).trans
    (dvd_prod_of_mem (fun w : IntegralTuple K f => (Algebra.norm ℤ
      (powerWord (fun i => (w i).val) u-powerWord (fun i => (w i).val) v)).natAbs) (mem_univ z))

#print axioms certificate_positive
#print axioms certificate_height
#print axioms certificate_dvd
end
end Erdos478.MultiplicativeErasures
