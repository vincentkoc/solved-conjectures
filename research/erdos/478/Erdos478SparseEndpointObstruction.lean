import Erdos478SparseCertificateHeight
import Erdos478SeparatedWordObstruction

/-! Separated endpoint types give a positive, uniformly bounded integer certificate for each array of nonzero rows. -/
namespace Erdos478.SparseCoordinates
open NumberField Polynomial LocalWitness LocalSpacing ProgressionErasures MultiplicativeErasures Finset
open scoped Classical
noncomputable section

theorem endpoint_sparse_obstruction {s t d : ℕ} (v : Fin (t*s) → EndpointType)
    (large : ∀ i,d<(v i).length) (sep : ∀ i j,i<j → (v i).length^2<(v j).length)
    (e : Fin t → ℕ) (inj : Function.Injective e) (pos : ∀ i,0<e i) (small : ∀ i,e i≤d) :
    ∃ (V : (Fin t → Fin s → ℤ) → ℕ) (C : ℕ),
      (∀ a,(∀ i,a i≠0) → 0<V a) ∧
      (∀ B a,(∀ i j,(a i j).natAbs≤B) → V a≤2^(C*(B+1))) ∧
      ∀ p [Fact p.Prime] a (y : Fin (t*s) → ZMod p),
        (∀ i,((v i).poly (ZMod p)).IsRoot (y i)) →
        (momentMatrix e a (endpointRows y)).det=0 → p∣V a := by
  let f (i : Fin (t*s)) := (v i).poly ℤ
  let F := ∏ i,(v i).poly ℚ
  let K := F.SplittingField
  let : NumberField K := ⟨⟩
  have lift (i) : ((v i).poly ℚ).map (algebraMap ℚ K)=(f i).map (Int.castRingHom K) := by
    simp [f,EndpointType.poly,translatedGap]
  have mon (i) : (f i).Monic := ((v i).degree ℤ).monic
  have sepK (i) : ((f i).map (Int.castRingHom K)).Separable := by
    rw [←lift]
    exact (translated_irreducible _ (v i).positive).separable.map
  have sp (i) : ((f i).map (Int.castRingHom K)).Splits := by
    rw [←lift]
    apply (SplittingField.splits F).of_dvd
    · exact ((monic_prod_of_monic _ _ (fun j _ => ((v j).degree ℚ).monic)).map _).ne_zero
    · exact Polynomial.map_dvd _ (dvd_prod_of_mem _ (mem_univ i))
  obtain ⟨C,ht⟩ := witness_certificate_bits (s:=s) K e f
  refine ⟨fun a => polynomialCertificate K f (witnessPolynomial e a),C,?_,ht,?_⟩
  · intro a non
    apply polynomial_certificate_pos
    intro z eq
    let x (i : Fin (t*s)) : K := ((z i).val:K)
    have roots (i) : aeval (x i) (translatedGap ℚ (v i).shift (v i).length)=0 := by
      have hr := (integralRootEquiv K (f i) (mon i) (z i)).prop
      have hr' := (mem_root_values ((mon i).map _) _).mp hr
      change ((f i).map (Int.castRingHom K)).eval (x i)=0 at hr'
      rw [←lift,eval_map] at hr'
      exact hr'
    apply factorial_moment_det _ _ x large sep roots e inj pos small a non
    have eqK := congrArg (algebraMap (𝓞 K) K) eq
    rwa [map_integerEval,eval_witnessPolynomial,map_zero] at eqK
  · intro p inst a y roots eq
    exact polynomial_certificate_dvd K f mon sepK sp y
      (by simpa only [f,EndpointType.poly,map_translated] using roots) (witnessPolynomial e a)
      ((eval_witnessPolynomial e a y).trans eq)

#print axioms endpoint_sparse_obstruction
end
end Erdos478.SparseCoordinates
