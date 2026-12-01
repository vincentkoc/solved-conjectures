import CunninghamJonesTameIntegralReduction
import CunninghamJonesTameRadicalFields
import CunninghamJonesLinearClassNorms
import CunninghamJonesFiniteDyadicDegrees

/-! Roots in the residue block at one generate a pure dyadic
extension when the block has odd size and the value at one has valuation one. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial UniqueFactorizationMonoid IntermediateField
open scoped Classical
noncomputable section

theorem block_root_field {a j : ℕ} (jp : 0<j) {Q : LocalPolynomial}
    (hq : Q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo))
    (block : (X-1:Binary)∣blockReduction Q) (odd : Odd Q.natDegree)
    (oneval : ‖(finiteModel (4*a+2) j).eval 1‖=‖(2:Dyadic)‖)
    {z : Dyadic} (root : z∈(Q.map (algebraMap ℚ_[2] Dyadic)).roots) :
    ∃ u : Dyadic,u^Q.natDegree=2 ∧ ℚ_[2]⟮z⟯=ℚ_[2]⟮u⟯ := by
  let A := integralRepresentative Q
  have fm := finite_monic (m:=4*a+2) jp
  obtain ⟨ae,am,_⟩ := integral_member fm hq
  have ar : z∈(A.map closureMap).roots := by rwa [closureMap,←Polynomial.map_map,ae]
  have ze : eval₂ closureMap z A=0 := by
    have h := isRoot_of_mem_roots ar
    simpa only [IsRoot,eval_map] using h
  have qi := ((Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq).1
  have zp := dyadic_minpoly_of_root am (by rwa [ae]) ar
  have md : (minpoly ℚ_[2] z).natDegree=Q.natDegree := by
    rw [ae] at zp
    exact congrArg natDegree zp.symm
  have ⟨red,de⟩ := finite_block_degree jp hq (irreducible_X_sub_C (1:ZMod 2)) (monic_X_sub_C _) block
  rw [natDegree_X_sub_C,mul_one] at de
  have spec : A.map PadicInt.toZMod=(X-1:Binary)^Q.natDegree := by
    change blockReduction Q=(X-1)^Q.natDegree
    simpa only [C_1,de] using red
  let T := A.comp (X+1)
  have ts : T.map PadicInt.toZMod=X^Q.natDegree := by
    simp [T,Polynomial.map_comp,spec,pow_comp,sub_comp]
  have tz : evalAt (z-1) T=0 := by
    change eval₂ closureMap (z-1) (A.comp (X+1))=0
    simpa only [eval₂_comp,eval₂_add,eval₂_X,eval₂_one,sub_add_cancel] using ze
  have size : ‖z-1‖^Q.natDegree=‖(2:Dyadic)‖ := by
    simpa only [Int.cast_one,oneval] using finite_linear_class_norm jp hq 1 (by simpa only [Int.cast_one,C_1] using block) root
  have two : ‖(2:Dyadic)‖<1 := by
    have h : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
    rw [h];norm_num
  have small : ‖z-1‖<1 := by
    by_contra! b
    exact (not_le.mpr two) (size ▸ one_le_pow₀ b)
  obtain ⟨u,up,um⟩ := radical_in_adjoin odd size (monomial_approx ts tz small size)
  have sub : ℚ_[2]⟮z-1⟯ ≤ ℚ_[2]⟮z⟯ := adjoin_simple_le_iff.mpr
    (sub_mem (mem_adjoin_simple_self _ _) (one_mem _))
  exact ⟨u,up,radical_field_eq odd up (sub um) md⟩

#print axioms block_root_field
end
end CunninghamChain.JonesFactorCounting.TameFields
