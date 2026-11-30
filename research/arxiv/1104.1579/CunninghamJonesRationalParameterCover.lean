import CunninghamJonesRegularRadicalDegree

/-! Identify the radical cover of the scaled parameter with a rational function field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
open scoped RatFunc
noncomputable section
variable {K : Type*} [Field K]

def coverPolynomial (b c : K) (d : ℕ) : K[X] := C c⁻¹*X^d + C b

theorem coverPolynomial_degree {b c : K} (hc : c≠0) (d : ℕ) :
    (coverPolynomial b c d).natDegree=d := by
  rw [coverPolynomial,natDegree_add_C,natDegree_C_mul (inv_ne_zero hc),natDegree_X_pow]

def polynomialParameterEquiv (p : K[X]) (hd : 0<p.natDegree) : RatFunc K ≃ₐ[K] baseField p :=
  RatFunc.algEquivOfTranscendental (parameter p)
    ((parameter p).transcendental_of_ne_C (parameter_nonconstant hd))

def coverHom (p : K[X]) (hp : 0<p.natDegree) (b c : K) (hc : c≠0) (d : ℕ) (hd : 0<d) :
    baseField p →ₐ[K] RatFunc K :=
  let q := coverPolynomial b c d
  (baseField q).val.comp ((polynomialParameterEquiv q ((coverPolynomial_degree hc d) ▸ hd)).toAlgHom.comp
    (polynomialParameterEquiv p hp).symm.toAlgHom)

theorem coverHom_gen {p : K[X]} (hp : 0<p.natDegree) (b c : K) (hc : c≠0) {d : ℕ} (hd : 0<d) :
    coverHom p hp b c hc d hd (AdjoinSimple.gen K (parameter p))=parameter (coverPolynomial b c d) := by
  simp [coverHom,polynomialParameterEquiv,RatFunc.algEquivOfTranscendental_symm_gen,
    RatFunc.algEquivOfTranscendental_X]

theorem coverHom_scaled {p : K[X]} (hp : 0<p.natDegree) (b c : K) (hc : c≠0) {d : ℕ} (hd : 0<d) :
    coverHom p hp b c hc d hd (scaledParameter p b c) = (RatFunc.X : RatFunc K)^d := by
  simp only [scaledParameter,map_mul,map_sub,AlgHom.commutes,coverHom_gen]
  simp [coverPolynomial,parameter,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
    RatFunc.algebraMap_eq_C,hc]

theorem rational_cover_splits_radical {p : K[X]} (hp : 0<p.natDegree) (b c : K) (hc : c≠0)
    {d : ℕ} (hd : 0<d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    letI : Algebra (baseField p) (RatFunc K) := (coverHom p hp b c hc d hd).toRingHom.toAlgebra
    IsSplittingField (baseField p) (RatFunc K) (X^d-C (scaledParameter p b c)) := by
  let h := coverHom p hp b c hc d hd
  let : Algebra (baseField p) (RatFunc K) := h.toRingHom.toAlgebra
  let a := scaledParameter p b c
  let f : (baseField p)[X] := X^d-C a
  have val : algebraMap (baseField p) (RatFunc K) a=RatFunc.X^d := coverHom_scaled hp b c hc hd
  change IsSplittingField (baseField p) (RatFunc K) f
  apply isSplittingField_iff_intermediateField.mpr
  constructor
  · simp only [f,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,val]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap K (RatFunc K)).injective) rfl
  · let U := IntermediateField.adjoin (baseField p) (f.rootSet (RatFunc K))
    have root : RatFunc.X ∈ f.rootSet (RatFunc K) := by
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero hd a)]
      simp [aeval_def,val]
    have g : (RatFunc.X : RatFunc K) ∈ U := subset_adjoin (baseField p) _ root
    have const (v : K) : RatFunc.C v ∈ U := by
      change algebraMap K (RatFunc K) v∈U
      rw [←h.commutes v]
      exact U.algebraMap_mem _
    have poly (v : K[X]) : parameter v ∈ U := by
      induction v using Polynomial.induction_on' with
      | add v w hv hw => simpa only [parameter,map_add] using U.add_mem hv hw
      | monomial n v =>
        rw [←C_mul_X_pow_eq_monomial]
        simpa [parameter,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using U.mul_mem (const v) (U.pow_mem g n)
    apply top_unique
    intro v _
    rw [←RatFunc.num_div_denom v]
    exact U.div_mem (poly _) (poly _)

#print axioms coverHom_scaled
#print axioms rational_cover_splits_radical
end
end CunninghamChain.JonesMonodromy
