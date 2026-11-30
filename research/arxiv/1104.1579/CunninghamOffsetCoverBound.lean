import CunninghamOffsetAvoidance

/-! Above twice the prefix length the two sets of forbidden residues cannot cover the field. -/
namespace CunninghamChain.ShiftedDivisor
open Finset

theorem large_survivor {q k : ℕ} (pr : q.Prime) (odd : 2<q) (large : 2*k<q) (h : ℕ) :
    ∃ a : ZMod q, a≠0 ∧ survives h k a := by
  classical
  let : Fact q.Prime := ⟨pr⟩
  by_cases kp : 0<k
  · have two : (2:ZMod q)≠0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) odd)
    let r (i : ℕ) := ((2:ZMod q)^i)⁻¹
    let A := (range k).image fun i => r i-(h:ZMod q)-1
    let B := (range k).image fun i => 1-r i
    have ua : A.card≤k := card_image_le.trans_eq (card_range k)
    have ub : B.card≤k := card_image_le.trans_eq (card_range k)
    obtain ⟨a,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (A∪B).card<(univ:Finset (ZMod q)).card by
        rw [card_univ,ZMod.card];have := card_union_le A B;omega)
    have ok : survives h k a := by
      intro i hi
      have nz := pow_ne_zero i two
      constructor <;> intro eq
      · apply out (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩))
        dsimp [r]
        field_simp
        linear_combination -eq
      · apply out (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩))
        dsimp [r]
        field_simp
        linear_combination eq
    exact ⟨a,survives_unit kp ok,ok⟩
  · exact ⟨1,one_ne_zero,fun i hi => by omega⟩

#print axioms large_survivor
end CunninghamChain.ShiftedDivisor
