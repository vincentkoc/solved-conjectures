import CunninghamJonesOddFrobeniusLift

/-! The lifted square automorphism generates the full local Galois group. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

theorem square_iterates {L : Type*} [Field L] [Algebra ℚ_[2] L]
    (σ : L ≃ₐ[ℚ_[2]] L) {a : L} (act : σ a=a^2) (n : ℕ) : (σ^n) a=a^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' σ]
    change σ ((σ^n) a)=_
    rw [ih,map_pow,act,←pow_mul,pow_succ']

theorem square_order_lower {L : Type*} [Field L] [Algebra ℚ_[2] L]
    {e : ℕ} (odd : Odd e) (σ : L ≃ₐ[ℚ_[2]] L) {a : L} (prim : IsPrimitiveRoot a e)
    (act : σ a=a^2) : orderOf (2:ZMod e)∣orderOf σ := by
  have fix : a^(2^orderOf σ)=a^1 := by
    rw [←square_iterates σ act,pow_orderOf_eq_one];simp
  have finite := isOfFinOrder_iff_pow_eq_one.mpr ⟨e,odd.pos,prim.pow_eq_one⟩
  have modEq := finite.pow_eq_pow_iff_modEq.mp fix
  rw [←prim.eq_orderOf] at modEq
  rw [orderOf_dvd_iff_pow_eq_one]
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr modEq

theorem odd_frobenius_generator {m j : ℕ} (even : Even m) (odd : Odd j)
    {z : Dyadic} (prim : IsPrimitiveRoot z j) :
    let E := localSplitting (finiteLocal m j)
    ∃ σ : E ≃ₐ[ℚ_[2]] E, orderOf σ=orderOf (2:ZMod j) ∧
      (∀ x : E, x.val=z → (σ x).val=z^2) ∧ Subgroup.zpowers σ=⊤ := by
  let P := finiteLocal m j
  let E := localSplitting P
  let : P.IsSplittingField ℚ_[2] E := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ_[2] E := IsSplittingField.finiteDimensional E P
  let : Normal ℚ_[2] E := Normal.of_isSplittingField P
  let : IsGalois ℚ_[2] E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have field : E=ℚ_[2]⟮z⟯ := even_odd_field even odd prim
  have belongs : z∈E := field ▸ mem_adjoin_simple_self _ _
  let a : E := ⟨z,belongs⟩
  have ap : IsPrimitiveRoot a j := by
    apply (IsPrimitiveRoot.map_iff_of_injective (f:=E.val.toMonoidHom) E.val.injective).mp
    exact prim
  obtain ⟨τ,hτ⟩ := square_lift odd prim
  let σ := τ.restrictNormal E
  have act : σ a=a^2 := by
    apply Subtype.ext
    exact (τ.restrictNormal_commutes E a).trans hτ
  have card : Nat.card (E ≃ₐ[ℚ_[2]] E)=orderOf (2:ZMod j) := by
    rw [IsGalois.card_aut_eq_finrank,←canonical_degree P];exact odd_canonical_degree even odd
  have pos : 0<orderOf σ := orderOf_pos σ
  have eq : orderOf σ=Nat.card (E ≃ₐ[ℚ_[2]] E) := le_antisymm orderOf_le_card
    (card ▸ Nat.le_of_dvd pos (square_order_lower odd σ ap act))
  refine ⟨σ,eq.trans card,?_,?_⟩
  · intro x hx
    exact (τ.restrictNormal_commutes E x).trans (by change τ x.val=z^2;rw [hx,hτ])
  · exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers,eq])

#print axioms square_order_lower
#print axioms odd_frobenius_generator
end
end CunninghamChain.JonesFactorCounting.TameFields
