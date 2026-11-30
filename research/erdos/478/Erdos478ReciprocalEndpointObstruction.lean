import Erdos478ReciprocalCertificateBits
import Erdos478SeparatedWordObstruction

/-! Each tuple of separated gap lengths gives positive, bounded integer obstructions to every modular pole parameter. -/
namespace Erdos478.ProjectiveErasures
open NumberField Polynomial LocalWitness LocalSpacing ProgressionErasures MultiplicativeErasures Finset
open scoped Classical
noncomputable section

theorem reciprocal_endpoint_obstruction {s t : ℕ} (e : Fin (s+t) → EndpointType) (large : ∀ i,s+1<(e i).length)
    (sep : ∀ i j,i<j → (e i).length^2<(e j).length) :
    ∃ (V : (Fin s → ℤ) → (Fin t → ℤ) → ℕ) (C : ℕ),
      (∀ a b,a≠0 → b≠0 → 0<V a b) ∧
      (∀ B a b,(∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) → V a b≤2^(C*(B+1))) ∧
      ∀ p [Fact p.Prime] a b, a≠0 → ∀ (y : Fin (s+t) → ZMod p),
        (∀ i,((e i).poly (ZMod p)).IsRoot (y i)) → CommonParameter a b y → p∣V a b := by
  let f (i : Fin (s+t)) := (e i).poly ℤ
  let F := ∏ i,(e i).poly ℚ
  let K := F.SplittingField
  let : NumberField K := ⟨⟩
  have lift (i) : ((e i).poly ℚ).map (algebraMap ℚ K)=(f i).map (Int.castRingHom K) := by
    simp [f,EndpointType.poly,translatedGap]
  have mon (i) : (f i).Monic := ((e i).degree ℤ).monic
  have sepK (i) : ((f i).map (Int.castRingHom K)).Separable := by
    rw [←lift]
    exact (translated_irreducible _ (e i).positive).separable.map
  have sp (i) : ((f i).map (Int.castRingHom K)).Splits := by
    rw [←lift]
    apply (SplittingField.splits F).of_dvd
    · exact ((monic_prod_of_monic _ _ (fun j _ => ((e j).degree ℚ).monic)).map _).ne_zero
    · exact Polynomial.map_dvd _ (dvd_prod_of_mem _ (mem_univ i))
  let val (z : IntegralTuple K f) (i : Fin (s+t)) : K := ((z i).val:K)
  have charRoots (z : IntegralTuple K f) (i) : aeval (val z i) (translatedGap ℚ (e i).shift (e i).length)=0 := by
    have hr := (integralRootEquiv K (f i) (mon i) (z i)).prop
    have hr' := (mem_root_values ((mon i).map _) _).mp hr
    change ((f i).map (Int.castRingHom K)).eval (val z i)=0 at hr'
    rw [←lift,eval_map] at hr'
    exact hr'
  obtain ⟨C,ht⟩ := resultant_certificate_bits (s:=s) (n:=t) K f
  refine ⟨resultantCertificate K f,C,?_,ht,?_⟩
  · intro a b na nb
    apply resultant_certificate_positive
    intro z eq
    have bad := separated_resultant (fun i => (e i).shift) (fun i => (e i).length)
      (val z) large sep (charRoots z) a b na nb
    have eqK := congrArg (algebraMap (𝓞 K) K) eq
    rw [tupleResultant,map_actual_resultant _ Subtype.val_injective,map_leftRow,map_rightRow,map_zero] at eqK
    exact bad eqK
  · intro p inst a b na y roots common
    refine resultant_certificate_dvd K f mon sepK sp y ?_ a b common ?_
    · simpa only [f,EndpointType.poly,map_translated] using roots
    · intro z
      have inj := separated_endpoints_injective (fun i => (e i).shift) (fun i => (e i).length)
        (val z) (fun i => (e i).positive) sep (charRoots z)
      have d := positive_left_degree a (val z) na inj
      convert d using 1
      simpa only [val,map_leftRow] using (natDegree_map_eq_of_injective (p:=leftRow a (fun i => (z i).val))
        (f:=algebraMap (𝓞 K) K) Subtype.val_injective).symm

#print axioms reciprocal_endpoint_obstruction
end
end Erdos478.ProjectiveErasures
