import Erdos478PolynomialRelationHeight
import Erdos478TransformedGapRelations

/-! A uniform integer obstruction for every bounded polynomial transform of a fixed tuple of endpoint types. -/
namespace Erdos478.PolynomialErasures
open NumberField Polynomial LocalWitness LocalSpacing ProgressionErasures MultiplicativeErasures Finset
open scoped Classical
noncomputable section

theorem coordinate_certificate_bits (K : Type*) [Field K] [NumberField K] {s d : ℕ} (f : Fin s → ℤ[X]) :
    ∃ C : ℕ,∀ h B (v : Fin (d+1) → ℤ) (a : Fin s → ℤ) (word : Bool),
      (∀ j,(v j).natAbs≤2^h) → (∀ i,(a i).natAbs≤B) →
      coordinateCertificate K f word v a≤2^(C*(B+1)*(h+1)) := by
  classical
  choose c _ ht using fun z : IntegralTuple K f => norm_relation_bits (d:=d) (fun i => (z i).val)
  refine ⟨∑ z,c z,?_⟩
  intro h B v a word hv ha
  unfold coordinateCertificate
  calc
    _≤∏ z : IntegralTuple K f,2^(c z*(B+1)*(h+1)) := prod_le_prod' (fun z _ => ht z h B v a word hv ha)
    _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul,←sum_mul]

theorem endpoint_coordinate_obstruction {s d : ℕ} (t : Fin s → EndpointType)
    (large : ∀ i,6≤(t i).length ∧ 2*d<(t i).length)
    (sep : ∀ i j,i<j → (t i).length^2<(t j).length) :
    ∃ (V : Bool → (Fin (d+1) → ℤ) → (Fin s → ℤ) → ℕ) (C : ℕ),
      (∀ word c a,0<(coefficientsPoly c).natDegree → a≠0 → 0<V word c a) ∧
      (∀ h B c a word,(∀ j,(c j).natAbs≤2^h) → (∀ i,(a i).natAbs≤B) → V word c a≤2^(C*(B+1)*(h+1))) ∧
      ∀ p [Fact p.Prime] c a (y : Fin s → ZMod p) word,
        (∀ i,((t i).poly (ZMod p)).IsRoot (y i)) → relationValue word a (fun i => coordinateValue c (y i))=0 →
        p∣V word c a := by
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
  obtain ⟨C,ht⟩ := coordinate_certificate_bits (d:=d) K f
  refine ⟨coordinateCertificate K f,C,?_,ht,?_⟩
  · intro word c a positive nz
    apply coordinate_certificate_positive
    intro z eq
    let x (i : Fin s) : K := ((z i).val:K)
    have roots (i) : aeval (x i) (translatedGap ℚ (t i).shift (t i).length)=0 := by
      have hr := (integralRootEquiv K (f i) (mon i) (z i)).prop
      have hr' := (mem_root_values ((mon i).map _) _).mp hr
      change ((f i).map (Int.castRingHom K)).eval (x i)=0 at hr'
      rw [←lift,eval_map] at hr'
      exact hr'
    have bad := transformed_relation_nonzero (fun i => (t i).shift) (fun i => (t i).length)
      x c positive large sep roots word nz
    have eqK := congrArg (algebraMap (𝓞 K) K) eq
    exact bad (by simpa only [map_relationValue,map_coordinateValue,map_zero,x] using eqK)
  · intro p inst c a y word roots eq
    apply coordinate_certificate_dvd K f mon sepK sp y _ word c a eq
    simpa only [f,EndpointType.poly,map_translated] using roots

#print axioms coordinate_certificate_bits
#print axioms endpoint_coordinate_obstruction
end
end Erdos478.PolynomialErasures
