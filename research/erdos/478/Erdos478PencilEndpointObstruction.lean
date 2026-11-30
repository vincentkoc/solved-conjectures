import Erdos478PencilMinorHeight
import Erdos478SeparatedPencilMinor
import Erdos478SeparatedWordObstruction

/-! The integer certificate for a fixed endpoint-type tuple detects every modular zero
of the two-row determinant. Its size bound has no pencil coefficients. -/
namespace Erdos478.QuadraticPencils
open NumberField Polynomial LocalWitness LocalSpacing ProgressionErasures MultiplicativeErasures Finset
open scoped Classical
noncomputable section

theorem minor_certificate_bits (K : Type*) [Field K] [NumberField K] {s t : ℕ} (f : Fin (s+t) → ℤ[X]) :
    ∃ C : ℕ,∀ B (a : Fin s → ℤ) (b : Fin t → ℤ),(∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) →
      minorCertificate K f a b≤2^(C*(B+1)) := by
  choose c ht using fun z : IntegralTuple K f => norm_minor_bits (s:=s) (t:=t) (fun i => (z i).val)
  refine ⟨∑ z,c z,fun B a b ha hb => ?_⟩
  unfold minorCertificate
  calc
    _≤∏ z : IntegralTuple K f,2^(c z*(B+1)) := prod_le_prod' fun z _ => ht z B a b ha hb
    _=_ := by rw [prod_pow_eq_pow_sum,←sum_mul]

theorem endpoint_minor_obstruction {s t : ℕ} (e : Fin (s+t) → EndpointType) (large : ∀ i,2<(e i).length)
    (sep : ∀ i j,i<j → (e i).length^2<(e j).length) :
    ∃ (V : (Fin s → ℤ) → (Fin t → ℤ) → ℕ) (C : ℕ),
      (∀ a b,a≠0 → b≠0 → 0<V a b) ∧
      (∀ B a b,(∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) → V a b≤2^(C*(B+1))) ∧
      ∀ p [Fact p.Prime] a b (y : Fin (s+t) → ZMod p),
        (∀ i,((e i).poly (ZMod p)).IsRoot (y i)) → tupleMinor a b y=0 → p∣V a b := by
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
  obtain ⟨C,ht⟩ := minor_certificate_bits (s:=s) (t:=t) K f
  refine ⟨minorCertificate K f,C,?_,ht,?_⟩
  · intro a b na nb
    apply minor_certificate_positive
    intro z eq
    let x (i : Fin (s+t)) : K := ((z i).val:K)
    have roots (i) : aeval (x i) (translatedGap ℚ (e i).shift (e i).length)=0 := by
      have hr := (integralRootEquiv K (f i) (mon i) (z i)).prop
      have hr' := (mem_root_values ((mon i).map _) _).mp hr
      change ((f i).map (Int.castRingHom K)).eval (x i)=0 at hr'
      rw [←lift,eval_map] at hr'
      exact hr'
    have bad := separated_pencil_minor (fun i => (e i).shift) (fun i => (e i).length) x large sep roots a b na nb
    have eqK := congrArg (algebraMap (𝓞 K) K) eq
    rw [map_tupleMinor,map_zero] at eqK
    exact bad eqK
  · intro p inst a b y roots eq
    apply minor_certificate_dvd K f mon sepK sp y _ a b eq
    simpa only [f,EndpointType.poly,map_translated] using roots

#print axioms minor_certificate_bits
#print axioms endpoint_minor_obstruction
end
end Erdos478.QuadraticPencils
