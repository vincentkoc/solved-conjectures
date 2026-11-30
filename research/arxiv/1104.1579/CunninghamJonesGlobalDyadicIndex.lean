import CunninghamJonesDyadicRootContent
import CunninghamJonesIntegralRootNorms
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-! A global algebraic integer cannot contribute a denominator of two to the Jones power order. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Algebra
open scoped Polynomial
noncomputable section

theorem integral_dyadic_bounded {z : Dyadic} (hi : IsIntegral ℤ z) : ‖z‖≤1 := by
  obtain ⟨T,tm,te⟩ := hi
  apply integral_equation_norm (tm.map (Int.castRingHom ℤ_[2]))
  rwa [dyadicEval_int]

theorem integer_multiple_root_bound {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (pb : PowerBasis ℚ K)
    {P W : ℤ[X]} (mp : minpoly ℚ pb.gen=P.map (Int.castRingHom ℚ)) {x : K}
    (int : IsIntegral ℤ x) {s : ℕ} (rep : aeval pb.gen W=((2:K)^s)*x) : rootBound P W s := by
  intro z hz
  have root : aeval z (minpoly ℚ pb.gen)=0 := by
    rw [mp,aeval_def,eval₂_map]
    have eqn : (algebraMap ℚ Dyadic).comp (Int.castRingHom ℚ)=Int.castRingHom Dyadic := Subsingleton.elim _ _
    rw [eqn,←eval_map]
    exact isRoot_of_mem_roots hz
  let h := pb.lift z root
  have gen : h pb.gen=z := pb.lift_gen z root
  have value : atRoot z W=(2:Dyadic)^s*h x := by
    have hrep := congrArg h rep
    have hv := aeval_algHom_apply h.toRingHom.toIntAlgHom pb.gen W
    rw [show (h.toRingHom.toIntAlgHom pb.gen)=z from gen] at hv
    change aeval z W=h (aeval pb.gen W) at hv
    change aeval z W=_
    rw [hv,hrep,map_mul,map_pow,map_ofNat]
  have two := norm_two_scalar z s
  simp only [atRoot_int_constant,Int.cast_pow,Int.cast_ofNat] at two
  rw [value,norm_mul,two]
  exact mul_le_of_le_one_right (by unfold radius; positivity) (integral_dyadic_bounded (map_isIntegral_int h int))

theorem global_power_order_two_saturated {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (pb : PowerBasis ℚ K)
    (a : ℕ) {j : ℕ} (jp : 0<j)
    (mp : minpoly ℚ pb.gen=(jonesSumPolynomial (4*a+2) j).map (Int.castRingHom ℚ))
    {x : K} (int : IsIntegral ℤ x) (hx : 2*x∈Algebra.adjoin ℤ {pb.gen}) :
    x∈Algebra.adjoin ℤ {pb.gen} := by
  let P := jonesSumPolynomial (4*a+2) j
  rw [adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨W,hw⟩ := hx
  change aeval pb.gen W=2*x at hw
  have fx : aeval pb.gen P=0 := by
    have h := minpoly.aeval ℚ pb.gen
    rw [mp,aeval_def,eval₂_map] at h
    have eqn : (algebraMap ℚ K).comp (Int.castRingHom ℚ)=algebraMap ℤ K := Subsingleton.elim _ _
    rwa [eqn] at h
  have bound : rootBound P W 1 :=
    integer_multiple_root_bound pb mp int (by simpa only [pow_one] using hw)
  obtain ⟨V,hv⟩ := (finite_root_content a jp W 1).mp bound
  have reduced := aeval_modByMonic_eq_self_of_root (p:=W) fx
  rw [hv,map_mul,aeval_C,pow_one,map_ofNat,hw] at reduced
  have vx : aeval pb.gen V=x := mul_left_cancel₀ (by norm_num : (2:K)≠0) reduced
  rw [←vx]
  exact aeval_mem_adjoin_singleton _ _

#print axioms integer_multiple_root_bound
#print axioms global_power_order_two_saturated
end
end CunninghamChain.JonesFactorCounting
