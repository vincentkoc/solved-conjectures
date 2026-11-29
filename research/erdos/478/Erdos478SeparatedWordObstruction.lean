import Erdos478MultiplicativeGapIndependence
import Erdos478PowerWordCertificate
import Erdos478ModularProgressionCertificate
import Mathlib.FieldTheory.SplittingField.Construction

/-! Square-separated gap types admit one positive integer obstruction for
each nonzero signed exponent vector. Its size is at most exponential in the
largest exponent; all primes carrying that modular relation divide it. -/
namespace Erdos478.MultiplicativeErasures
open NumberField Polynomial LocalWitness LocalSpacing ProgressionErasures Finset
open scoped Classical
noncomputable section

def posPart {s : ℕ} (a : Fin s → ℤ) (i : Fin s) := (a i).toNat
def negPart {s : ℕ} (a : Fin s → ℤ) (i : Fin s) := (-(a i)).toNat

def WordRelation {s : ℕ} {R : Type*} [CommMonoid R] (a : Fin s → ℤ) (y : Fin s → R) : Prop :=
  (∏ i,(y i)^(posPart a i))=∏ i,(y i)^(negPart a i)

theorem gap_word_obstruction {s : ℕ} (t : Fin s → EndpointType) (large : ∀ i,6≤(t i).length)
    (sep : ∀ i j,i<j → (t i).length^2<(t j).length) :
    ∃ (V : (Fin s → ℤ) → ℕ) (C : ℕ),0<C ∧ (∀ a,a≠0 → 0<V a) ∧
      (∀ B a,(∀ i,(a i).natAbs≤B) → V a≤C^(B+1)) ∧
      ∀ p [Fact p.Prime] (a : Fin s → ℤ) (y : Fin s → ZMod p),
        (∀ i,((t i).poly (ZMod p)).IsRoot (y i)) → WordRelation a y → p∣V a := by
  let f (i : Fin s) := (t i).poly ℤ
  let F := ∏ i,(t i).poly ℚ
  let K := F.SplittingField
  let : NumberField K := ⟨⟩
  have lift (i : Fin s) : ((t i).poly ℚ).map (algebraMap ℚ K)=(f i).map (Int.castRingHom K) := by
    simp [f,EndpointType.poly,translatedGap]
  have mon (i) : (f i).Monic := ((t i).degree ℤ).monic
  have sepK (i) : ((f i).map (Int.castRingHom K)).Separable := by
    rw [←lift]
    exact (translated_irreducible _ (t i).positive).separable.map
  have sp (i) : ((f i).map (Int.castRingHom K)).Splits := by
    rw [←lift]
    apply (SplittingField.splits F).of_dvd
    · exact ((monic_prod_of_monic _ _ (fun j _ => ((t j).degree ℚ).monic)).map _).ne_zero
    · exact Polynomial.map_dvd _ (dvd_prod_of_mem _ (mem_univ i))
  obtain ⟨C,cp,bound⟩ := certificate_height K f
  refine ⟨fun a => wordCertificate K f (posPart a) (negPart a),C,cp,?_,?_,?_⟩
  · intro a nz
    apply certificate_positive
    intro z eq
    let x (i : Fin s) : K := ((z i).val:K)
    have roots (i) : aeval (x i) (translatedGap ℚ (t i).shift (t i).length)=0 := by
      have hr := (integralRootEquiv K (f i) (mon i) (z i)).prop
      have hr' := (mem_root_values ((mon i).map _) _).mp hr
      change ((f i).map (Int.castRingHom K)).eval (x i)=0 at hr'
      rw [←lift,eval_map] at hr'
      exact hr'
    have inj := separated_endpoint_powers (fun i => (t i).shift) (fun i => (t i).length) x large sep roots
    have equal := congrArg (algebraMap (𝓞 K) K) eq
    simp only [powerWord,map_prod,map_pow] at equal
    have both : posPart a=negPart a := inj equal
    apply nz
    funext i
    have h := congrFun both i
    change (a i).toNat=(-(a i)).toNat at h
    change a i=0
    omega
  · intro B a h
    apply bound
    · intro i;have := h i;dsimp [posPart];omega
    · intro i;have := h i;dsimp [negPart];omega
  · intro p inst a y roots rel
    apply certificate_dvd K f mon sepK sp y _ _ _ rel
    simpa only [f,EndpointType.poly,map_translated] using roots

#print axioms gap_word_obstruction
end
end Erdos478.MultiplicativeErasures
