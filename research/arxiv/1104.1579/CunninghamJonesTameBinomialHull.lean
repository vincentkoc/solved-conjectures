import CunninghamJonesTameSplittingClosures

/-! Inside a fixed algebraic closure the odd binomial splitting field
is obtained by adjoining a radical to the cyclotomic field. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem radical_hull {e : ℕ} (ep : 0<e) {z u : Dyadic} (prim : IsPrimitiveRoot z e)
    (root : u^e=2) : localSplitting (binomial e)=(ℚ_[2]⟮z⟯⟮u⟯).restrictScalars ℚ_[2] := by
  letI : NeZero e := ⟨ep.ne'⟩
  have un : u≠0 := by
    intro h
    rw [h,zero_pow ep.ne'] at root
    exact (by norm_num : (0:Dyadic)≠2) root
  have roots (y : Dyadic) : y∈(binomial e).rootSet Dyadic ↔ y^e=2 := by
    rw [(monic_X_pow_sub_C (2:ℚ_[2]) ep.ne').mem_rootSet]
    simp [sub_eq_zero,map_ofNat]
  rw [adjoin_adjoin_left]
  let S := ({z}:Set Dyadic) ∪ {u}
  let L := IntermediateField.adjoin ℚ_[2] S
  have zm : z∈L := IntermediateField.subset_adjoin _ _ (Set.mem_union_left _ rfl)
  have um : u∈L := IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ rfl)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    have unit : (y/u)^e=1 := by rw [div_pow,(roots y).mp hy,root];norm_num
    obtain ⟨i,_,eq⟩ := prim.eq_pow_of_pow_eq_one unit
    have mem : y/u∈L := eq ▸ pow_mem zm i
    exact (div_mul_cancel₀ y un) ▸ L.mul_mem mem um
  · apply IntermediateField.adjoin_le_iff.mpr
    have rad : u∈localSplitting (binomial e) := IntermediateField.subset_adjoin _ _ ((roots _).mpr root)
    have both : z*u∈localSplitting (binomial e) := IntermediateField.subset_adjoin _ _
      ((roots _).mpr (by rw [mul_pow,prim.pow_eq_one,one_mul,root]))
    have zz : z∈localSplitting (binomial e) := (mul_div_cancel_right₀ z un) ▸
      (localSplitting (binomial e)).div_mem both rad
    exact Set.union_subset (Set.singleton_subset_iff.mpr zz) (Set.singleton_subset_iff.mpr rad)

#print axioms radical_hull
end
end CunninghamChain.JonesFactorCounting.TameFields
