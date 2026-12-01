import CunninghamJonesEvenOddSplitting
import CunninghamJonesTameCyclotomicBlocks

/-! The square map on odd roots of unity lifts to a dyadic automorphism.
Reduction modulo two approximates a conjugate and separation identifies it. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

theorem binary_square (P : Binary) : P.comp (X^2)=P^2 := by
  simpa only [ZMod.frobenius_zmod,Polynomial.map_id,expand_eq_comp_X_pow]
    using (map_frobenius_expand 2 P)

theorem square_residue_bound (A : DyadicPolynomial) {z : Dyadic}
    (bound : ‖z‖≤1) (rt : evalAt z A=0) : ‖evalAt (z^2) A‖<1 := by
  have div := reduce_zero (F:=A.comp (X^2)-A^2) (by simp [Polynomial.map_comp,binary_square])
  obtain ⟨D,id⟩ := div
  have e := congrArg (evalAt z) id
  have comp : evalAt z (A.comp (X^2))=evalAt (z^2) A := by
    change eval₂ closureMap z (A.comp (X^2))=eval₂ closureMap (z^2) A
    rw [eval₂_comp];simp
  simp only [map_sub,comp,map_pow,rt,zero_pow (by decide : 2≠0),sub_zero,map_mul,map_ofNat] at e
  rw [e,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (eval_bound bound D)).trans_lt
    (even_constant_small (m:=2) (by decide))

theorem square_conjugate {e : ℕ} (odd : Odd e) {z : Dyadic} (prim : IsPrimitiveRoot z e) :
    IsConjRoot ℚ_[2] z (z^2) := by
  obtain ⟨A,mon,eq,_,_⟩ := cyclotomic_residue odd prim
  have rt : evalAt z A=0 := by
    change eval₂ closureMap z A=0
    rw [←eval_map,closureMap,←Polynomial.map_map,eq,eval_map_algebraMap,minpoly.aeval]
  have small := square_residue_bound A (root_unit_norm odd.pos prim.pow_eq_one).le rt
  have ev : ((minpoly ℚ_[2] z).map (algebraMap ℚ_[2] Dyadic)).eval (z^2)=evalAt (z^2) A := by
    rw [←eq,Polynomial.map_map,eval_map];rfl
  obtain ⟨v,mem,near⟩ := near_root_of_small_value _ (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (z^2) (ev ▸ small)
  have divides : minpoly ℚ_[2] z ∣ X^e-1 := minpoly.dvd _ _ (by simp [prim.pow_eq_one])
  have hz : v^e=1 := by
    obtain ⟨Q,eqQ⟩ := divides
    have evQ := congrArg (aeval v) eqQ
    apply sub_eq_zero.mp
    simpa [Polynomial.aeval_eq_zero_of_mem_rootSet mem] using evQ
  have vnorm := root_unit_norm odd.pos hz
  have same : z^2=v := by
    by_contra ne
    have apart := separated odd (x:=z^2) (y:=v) (fun h => by simp [h] at vnorm)
      (by rw [←pow_mul,mul_comm, pow_mul,prim.pow_eq_one,one_pow,hz]) ne
    exact (not_lt_of_ge (vnorm ▸ apart)) near
  exact (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z)).mpr (same ▸ mem)

theorem square_lift {e : ℕ} (odd : Odd e) {z : Dyadic} (prim : IsPrimitiveRoot z e) :
    ∃ σ : Dyadic ≃ₐ[ℚ_[2]] Dyadic, σ z=z^2 :=
  (square_conjugate odd prim).symm.exists_algEquiv

theorem odd_canonical_degree {m j : ℕ} (even : Even m) (odd : Odd j) :
    finrank ℚ_[2] (finiteLocal m j).SplittingField=orderOf (2:ZMod j) := by
  let : NeZero (j:Dyadic) := ⟨Nat.cast_ne_zero.mpr odd.pos.ne'⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (cyclotomic j Dyadic) (degree_cyclotomic_pos j Dyadic odd.pos).ne'
  have hz := isRoot_cyclotomic_iff.mp hz
  obtain ⟨A,mon,eq,_,deg⟩ := cyclotomic_residue odd hz
  rw [canonical_degree,even_odd_field even odd hz,adjoin.finrank (Algebra.IsIntegral.isIntegral _),←eq,mon.natDegree_map,deg]

#print axioms square_lift
#print axioms odd_canonical_degree
end
end CunninghamChain.JonesFactorCounting.TameFields
