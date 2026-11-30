import CunninghamJonesFiniteRootBounds

/-! Evaluation at an integral conjugate detects divisibility by its binary residual factor. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem dyadic_minpoly_of_root {A : DyadicPolynomial} (am : A.Monic)
    (ai : Irreducible (A.map embedTwo)) {z : Dyadic} (hz : z∈(A.map closureMap).roots) :
    A.map embedTwo=localPoly z := by
  have root := isRoot_of_mem_roots hz
  apply minpoly.eq_of_irreducible_of_monic ai _ (am.map _)
  simpa only [Polynomial.IsRoot,closureMap,←map_map,eval_map_algebraMap] using root

theorem root_residue_test {A : DyadicPolynomial} (am : A.Monic)
    (ai : Irreducible (A.map embedTwo)) {g : Binary} (gi : Irreducible g)
    (gd : g∣A.map PadicInt.toZMod) {z : Dyadic} (hz : z∈(A.map closureMap).roots)
    (zp : ‖z‖≤1) (W : ℤ[X]) : ‖atRoot z W‖<1 ↔ g∣W.map (reduction 1) := by
  obtain ⟨y,hy,small⟩ := root_above_integral_factor am gi gd
  have eq := (dyadic_minpoly_of_root am ai hz).symm.trans (dyadic_minpoly_of_root am ai hy)
  have a := (conjugate_norm eq (residueLift g)).trans_lt small
  constructor
  · intro b
    by_contra non
    exact disjoint_small_values (A:=residueLift g) (B:=W)
      (by rw [residueLift_spec];exact gi.coprime_iff_not_dvd.mpr non) zp a b
  · rintro ⟨D,hd⟩
    let U := residueLift g * residueLift D
    have red : W.map (reduction 1)=U.map (reduction 1) := by
      simpa only [U,Polynomial.map_mul,residueLift_spec] using hd
    have delta := (congruent_eval red zp).trans_lt (show radius 1<1 by norm_num [radius])
    rw [map_sub] at delta
    have us : ‖atRoot z U‖<1 := by
      dsimp only [U];rw [map_mul,norm_mul]
      simpa using mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a (integral_eval zp (residueLift D))
        (norm_nonneg _) zero_lt_one
    have triangle := (IsUltrametricDist.norm_add_le_max (atRoot z W-atRoot z U) (atRoot z U)).trans_lt (max_lt delta us)
    simpa using triangle

theorem finite_constant_norm (a : ℕ) : ‖((4*a+2:ℕ):Dyadic)‖=‖(2:Dyadic)‖ := by
  have two : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
  have small : ‖(2:Dyadic)*a‖<1 := by
    rw [norm_mul,two]
    have aBound := IsUltrametricDist.norm_natCast_le_one Dyadic a
    linarith
  have neq : ‖(2:Dyadic)*a‖≠‖(1:Dyadic)‖ := by simpa using small.ne
  have unit : ‖(2:Dyadic)*a+1‖=1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm neq,norm_one,max_eq_right small.le]
  rw [show ((4*a+2:ℕ):Dyadic)=2*(2*a+1) by push_cast;ring,norm_mul,unit,mul_one]

#print axioms root_residue_test
#print axioms finite_constant_norm
end
end CunninghamChain.JonesFactorCounting
