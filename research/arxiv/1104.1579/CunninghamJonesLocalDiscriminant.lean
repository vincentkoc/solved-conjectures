import CunninghamJonesIntegralLocalFactors
import CunninghamJonesDiscriminantSize

/-! The same integer discriminant controls the factors over the dyadic integers. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

noncomputable def integralModel (j : ℕ) : ℤ_[2][X] := (limitForm j).map (Int.castRingHom ℤ_[2])

theorem integral_model_map (j : ℕ) : (integralModel j).map embedTwo=rationalModel j := by
  rw [integralModel,rationalModel,Polynomial.map_map]
  congr 1

theorem integral_shape {j : ℕ} (hj : 0<j) : (integralModel j).natDegree=j+1 := by
  have h := rational_shape hj
  rwa [←integral_model_map,natDegree_map_eq_of_injective (show Function.Injective embedTwo from Subtype.val_injective)] at h

theorem derivative_cast {j : ℕ} : (integralModel j).derivative=(limitSlope j).map (Int.castRingHom ℤ_[2]) := by
  simp [integralModel,limitForm,limitSlope,derivative_pow,Nat.cast_add]
  ring

theorem discr_cast {j : ℕ} (hj : 0<j) :
    (limitDiscriminant j:ℤ_[2])=(integralModel j).resultant (integralModel j).derivative := by
  have d : (integralModel j).derivative.natDegree=j := by
    rw [natDegree_derivative,integral_shape hj]
    omega
  rw [derivative_cast,show ((limitSlope j).map (Int.castRingHom ℤ_[2])).natDegree=j from derivative_cast ▸ d,
    integral_shape hj,integralModel,resultant_map_map]
  rfl

theorem int_dvd_of_dyadic {N : ℤ} {e : ℕ} (div : (2:ℤ_[2])^e∣(N:ℤ_[2])) : (2:ℤ)^e∣N := by
  have trans := map_dvd (PadicInt.toZModPow (p:=2) e) div
  simp only [map_pow,map_ofNat,map_intCast] at trans
  have zero : (2:ZMod (2^e))^e=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^e)
  rw [zero,zero_dvd_iff] at trans
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd N (2^e)).mp trans

theorem local_subproduct {j : ℕ} (hj : 0<j) (s : Finset ↥(localFactors j)) :
    (∏ i∈s,integralFactor hj i)∣integralModel j := by
  let F := integralFactor hj
  have mon : (∏ i∈s,F i).Monic := monic_prod_of_monic _ _ fun i _ => (factor_spec hj i).2.2
  apply (map_dvd_map embedTwo Subtype.val_injective mon).mp
  rw [integral_model_map,Polynomial.map_prod]
  have lifts (i) : (F i).map embedTwo=i.val := (factor_spec hj i).1
  simp_rw [lifts]
  apply prod_dvd_of_coprime _ fun i _ => (local_properties hj i.property).2.2.1
  intro a _ b _ ne
  have A := local_properties hj a.property
  have B := local_properties hj b.property
  exact A.2.1.coprime_iff_not_dvd.mpr fun dv => ne (Subtype.ext (eq_of_monic_of_associated A.1 B.1
    (A.2.1.associated_of_dvd B.2.1 dv)))

#print axioms discr_cast
#print axioms int_dvd_of_dyadic
#print axioms local_subproduct
end CunninghamChain.JonesFactorCounting
