import CunninghamJonesToricMonodromy
import CunninghamJonesSplittingGroupOrder
import CunninghamJonesExponentialFamily

/-! Full geometric symmetric group for the actual bivariate Jones polynomial after every power substitution. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial MulAction
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev normalizedPullback (K : Type*) [Field K] (n d : ℕ) :=
  coveredFibre (geom K n) ((3:K)⁻¹) (-(3/2:K)) d

abbrev rationalPullback (K : Type*) [Field K] [CharZero K] (n d : ℕ) : (RatFunc K)[X] :=
  ((family ℚ n).map (raiseParameter K d)).map (algebraMap K[X] (RatFunc K))

theorem actual_pullback_model (n d : ℕ) :
    rationalPullback K n d = C (3/2:RatFunc K)*normalizedPullback K n d := by
  rw [rationalPullback,family_pullback,powerPullback]
  simp only [map_add,Bivariate.swap_Y,Bivariate.swap_C,map_pow,Polynomial.map_add,
    Polynomial.map_map]
  simp only [normalizedPullback,coveredFibre,coverPolynomial,parameter,exponentialModel,zeroFibre,
    Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,map_add,map_mul,
    map_inv₀,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  have coeffs : (algebraMap K[X] (RatFunc K)).comp C=algebraMap K (RatFunc K) := by
    ext a
    exact RatFunc.algebraMap_C a
  simp only [coeffs,map_div₀,map_ofNat,map_neg,RatFunc.algebraMap_eq_C]
  ring_nf
  rw [←Polynomial.C_mul]
  norm_num
  ring_nf
  rw [mul_assoc,←Polynomial.C_mul]
  norm_num

theorem normalized_pullback_shape [IsAlgClosed K] {n d : ℕ} (hn : 1<n) (hd : 0<d) :
    (normalizedPullback K n d).Monic ∧ (normalizedPullback K n d).Separable ∧
      (normalizedPullback K n d).natDegree=n := by
  let p := geom K n
  have hp : 0<p.natDegree := by rw [(geom_shape n).2];omega
  let b := (3:K)⁻¹
  let c := -(3/2:K)
  have hc : c≠0 := by dsimp [c];norm_num
  let h := coverHom p hp b c hc d hd
  have mg : (genericFibre p).map h.toRingHom = normalizedPullback K n d :=
    map_generic_to_cover hp b c hc hd
  have cs : (genericFibre p).Separable := by
    have mf := genericFibre_minpoly (geom_shape n).1 hp
    have hi : IsIntegral (baseField p) (RatFunc.X : RatFunc K) := by
      by_contra h
      exact (genericFibre_shape (geom_shape n).1 hp).1.ne_zero (mf.trans (minpoly.eq_zero h))
    rw [mf]
    exact (minpoly.irreducible hi).separable
  have sep : (normalizedPullback K n d).Separable := mg ▸ cs.map
  have deg : (normalizedPullback K n d).natDegree=n := by
    rw [←mg,natDegree_map,(genericFibre_shape (geom_shape n).1 hp).2,(geom_shape n).2]
  exact ⟨mg ▸ (genericFibre_shape (geom_shape n).1 hp).1.map h.toRingHom,sep,deg⟩

theorem actual_pullback_symmetric [IsAlgClosed K] {n d : ℕ} (hn : 1<n) (hd : 0<d) :
    let f := rationalPullback K n d
    Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) ∧
      Module.finrank (RatFunc K) f.SplittingField = n.factorial := by
  obtain ⟨_,sep,deg⟩ := normalized_pullback_shape (K:=K) hn hd
  have unit : (3/2:RatFunc K)≠0 := by norm_num
  rw [actual_pullback_model]
  have rank := (constant_multiple_splitting_degree (normalizedPullback K n d) unit).trans
    (jones_toric_splitting_degree hn hd)
  refine ⟨symmetric_of_splitting_degree (sep.unit_mul (isUnit_C.mpr unit.isUnit)) ?_,rank⟩
  rwa [natDegree_C_mul unit,deg]

#print axioms actual_pullback_model
#print axioms normalized_pullback_shape
#print axioms actual_pullback_symmetric
end
end CunninghamChain.JonesMonodromy
