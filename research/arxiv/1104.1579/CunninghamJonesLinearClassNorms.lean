import CunninghamJonesLocalResidueEvaluation
import CunninghamJonesFiniteBlockCorrespondence

/-! The local factor above a linear residue carries the entire valuation of the polynomial
at any integer representing that residue. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem integral_conjugate_product {A : DyadicPolynomial} (am : A.Monic)
    (ai : Irreducible (A.map embedTwo)) {z : Dyadic} (hz : z∈(A.map closureMap).roots) (c : ℤ) :
    ‖z-c‖^A.natDegree=‖A.eval (c:ℤ_[2])‖ := by
  let T := A.map closureMap
  have eq (y : Dyadic) (hy : y∈T.roots) : ‖(c:Dyadic)-y‖=‖z-c‖ := by
    have e := (dyadic_minpoly_of_root am ai hy).symm.trans (dyadic_minpoly_of_root am ai hz)
    have same := conjugate_norm e (X-C c)
    have value (v : Dyadic) : atRoot v (X-C c)=v-(c:Dyadic) := by
      change eval₂ (Int.castRingHom Dyadic) v (X-C c)=_
      rw [eval₂_sub,eval₂_X,eval₂_C]; rfl
    rw [value,value] at same
    exact (norm_sub_rev _ _).trans same
  have all (S : Multiset Dyadic) (hS : ∀ y∈S,‖(c:Dyadic)-y‖=‖z-c‖) :
      ‖(S.map ((c:Dyadic)-·)).prod‖=‖z-c‖^S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons y S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,hS _ (Multiset.mem_cons_self ..),
        ih (fun v hv => hS v (Multiset.mem_cons_of_mem hv)),Multiset.card_cons,pow_succ']
  have prod := all T.roots eq
  rw [←(IsAlgClosed.splits T).eval_eq_prod_roots_of_monic (am.map _) _,
    (IsAlgClosed.splits T).natDegree_eq_card_roots.symm] at prod
  have val : T.eval (c:Dyadic)=closureMap (A.eval (c:ℤ_[2])) := by
    simpa only [map_intCast] using (eval_map_apply (f:=closureMap) (p:=A) (c:ℤ_[2]))
  rw [val,norm_closureMap] at prod
  simpa only [T,am.natDegree_map] using prod.symm

theorem finite_linear_class_norm {a j : ℕ} (jp : 0<j) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) j).map embedTwo)) (c : ℤ)
    (gc : (X-C (c:ZMod 2))∣blockReduction q) {z : Dyadic}
    (hz : z∈(q.map (algebraMap ℚ_[2] Dyadic)).roots) :
    ‖z-c‖^q.natDegree=‖(finiteModel (4*a+2) j).eval (c:ℤ_[2])‖ := by
  let F := finiteModel (4*a+2) j
  have fm : F.Monic := finite_monic jp
  obtain ⟨qi,_,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨eq,am,B,ab⟩ := integral_member fm hq
  have cop := finite_factor_reductions_coprime jp (show integralRepresentative q*B∣F from ab ▸ dvd_refl F)
  have unit : ‖B.eval (c:ℤ_[2])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! low
    have even := (PadicInt.norm_lt_one_iff_dvd _).mp low
    have ker : B.eval (c:ℤ_[2])∈RingHom.ker (PadicInt.toZMod (p:=2)) := by
      rwa [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    have zero := (RingHom.mem_ker.mp ker)
    have dv : (X-C (c:ZMod 2))∣B.map PadicInt.toZMod := by
      apply dvd_iff_isRoot.mpr
      simpa only [IsRoot,←eval_map_apply,map_intCast] using zero
    exact (irreducible_X_sub_C (c:ZMod 2)).not_isUnit (cop.isUnit_of_dvd' gc dv)
  have aroot : z∈((integralRepresentative q).map closureMap).roots := by
    rwa [closureMap,←map_map,eq]
  have product := integral_conjugate_product am (by rwa [eq]) aroot c
  change _=‖F.eval _‖
  rw [ab,eval_mul,norm_mul,unit,mul_one]
  have degree := (am.natDegree_map embedTwo).symm.trans (congrArg natDegree eq)
  rwa [degree] at product

#print axioms integral_conjugate_product
#print axioms finite_linear_class_norm
end
end CunninghamChain.JonesFactorCounting
