import CunninghamJonesTameIntegralReduction

/-! Polynomials of degree below an irreducible residue polynomial
cannot exhibit cancellation at its integral root if a coefficient is a unit. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial
open scoped Classical
noncomputable section

theorem residue_norm {A R : DyadicPolynomial} (am : A.Monic)
    (irr : Irreducible (A.map PadicInt.toZMod)) (rn : R.map PadicInt.toZMod≠0)
    (degree : R.natDegree<A.natDegree) {z : Dyadic} (unit : ‖z‖≤1) (root : evalAt z A=0) :
    ‖evalAt z R‖=1 := by
  have no : ¬A.map PadicInt.toZMod∣R.map PadicInt.toZMod := by
    intro dv
    have bound := (natDegree_le_of_dvd dv rn).trans natDegree_map_le
    rw [am.natDegree_map] at bound
    omega
  obtain ⟨u,v,bez⟩ := (irr.isRelPrime_iff_not_dvd.mpr no).isCoprime
  have sur := Polynomial.map_surjective (f:=PadicInt.toZMod (p:=2)) (ZMod.ringHom_surjective _)
  obtain ⟨U,rfl⟩ := sur u
  obtain ⟨V,rfl⟩ := sur v
  obtain ⟨D,eq⟩ := reduce_zero (F:=U*A+V*R-1) (by
    simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,bez,sub_self])
  have a := congrArg (evalAt z) eq
  simp only [map_sub,map_add,map_mul,map_one,root,mul_zero,zero_add,map_ofNat] at a
  apply le_antisymm (eval_bound unit R)
  by_contra! lt
  have v := (mul_le_of_le_one_left (norm_nonneg (evalAt z R)) (eval_bound unit V)).trans_lt lt
  have two : ‖(2:Dyadic)‖<1 := by
    have h : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
    rw [h];norm_num
  have d := (mul_le_of_le_one_right (norm_nonneg (2:Dyadic)) (eval_bound unit D)).trans_lt two
  have h := (IsUltrametricDist.norm_add_le_max ((evalAt z) V * (evalAt z) R) (-(2*evalAt z D))).trans_lt
    (max_lt (by rwa [norm_mul]) (by rwa [norm_neg,norm_mul]))
  rw [show evalAt z V*evalAt z R+ -(2*evalAt z D)=1 by linear_combination a,norm_one] at h
  exact (lt_irrefl _) h

#print axioms residue_norm
end
end CunninghamChain.JonesFactorCounting.TameFields
