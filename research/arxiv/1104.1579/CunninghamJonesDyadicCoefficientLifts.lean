import CunninghamJonesDyadicRootContent

/-! Preserve the degree when lifting finite dyadic coefficient data to ordinary integers. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

def dyadicEval (z : Dyadic) : DyadicPolynomial →+* Dyadic := eval₂RingHom closureMap z

theorem dyadicEval_int (z : Dyadic) (W : ℤ[X]) :
    dyadicEval z (W.map (Int.castRingHom ℤ_[2]))=atRoot z W := by
  change eval₂ closureMap z (W.map _)=_
  rw [eval₂_map]
  have id : closureMap.comp (Int.castRingHom ℤ_[2])=Int.castRingHom Dyadic := Subsingleton.elim _ _
  rw [id];rfl

theorem dyadicEval_bounded {z : Dyadic} (zp : ‖z‖≤1) (A : DyadicPolynomial) :
    ‖dyadicEval z A‖≤1 := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  | monomial n c =>
    change ‖eval₂ closureMap z (monomial n c)‖≤1
    rw [eval₂_monomial,norm_mul,norm_pow,norm_closureMap]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (by positivity) (pow_le_one₀ (norm_nonneg _) zp)

theorem dyadic_scalar_bound {z : Dyadic} (zp : ‖z‖≤1) {A : DyadicPolynomial} {s : ℕ}
    (div : C ((2:ℤ_[2])^s)∣A) : ‖dyadicEval z A‖≤radius s := by
  obtain ⟨B,rfl⟩ := div
  have scalar := norm_two_scalar z s
  rw [←dyadicEval_int,Polynomial.map_C,map_pow,map_ofNat] at scalar
  rw [map_mul,norm_mul,scalar]
  exact mul_le_of_le_one_right (by unfold radius;positivity) (dyadicEval_bounded zp _)

theorem integral_coefficient_lift (A : DyadicPolynomial) (s : ℕ) :
    ∃ W : ℤ[X], W.degree≤A.degree ∧
      C ((2:ℤ_[2])^s)∣W.map (Int.castRingHom ℤ_[2])-A := by
  let f : ℤ_[2] →+* ZMod (2^s) := PadicInt.toZModPow s
  obtain ⟨W,eq,deg⟩ := exists_degree_eq_of_mem_lifts
    (Polynomial.map_surjective (f:=reduction s) (ZMod.ringHom_surjective _) (A.map f))
  refine ⟨W,deg.trans_le degree_map_le,(C_dvd_iff_dvd_coeff ..).mpr ?_⟩
  intro k
  apply Ideal.mem_span_singleton.mp
  change _∈Ideal.span {((2:ℕ):ℤ_[2])^s}
  rw [←PadicInt.ker_toZModPow (p:=2) s, RingHom.mem_ker]
  have mapEq : (W.map (Int.castRingHom ℤ_[2])).map f=A.map f := by
    rw [map_map]
    have id : f.comp (Int.castRingHom ℤ_[2])=reduction s := Subsingleton.elim _ _
    rwa [id]
  have sub : (W.map (Int.castRingHom ℤ_[2])-A).map f=0 := by rw [Polynomial.map_sub,mapEq,sub_self]
  exact (coeff_map ..).symm.trans ((congrArg (fun P : (ZMod (2^s))[X] => P.coeff k) sub).trans (coeff_zero _))

#print axioms dyadic_scalar_bound
#print axioms integral_coefficient_lift
end
end CunninghamChain.JonesFactorCounting
