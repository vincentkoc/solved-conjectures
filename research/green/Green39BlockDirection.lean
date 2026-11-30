import Green39ExpansionQuotients
import Green39LowBoundarySegments

/-! # A subgroup and one quotient direction at any target size -/

open Finset Green39ExpansionQuotients
open scoped Classical

namespace Green39BlockDirection
variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem exists_direction {k : ℕ} (pos : 0<k) (room : k<Fintype.card G) :
    ∃ (H : AddSubgroup G) (e : G ⧸ H), Nat.card H ≤ k ∧ k < Nat.card H*addOrderOf e := by
  classical
  let all := (univ : Finset (AddSubgroup G)).filter fun (H : AddSubgroup G) => Nat.card H ≤ k
  have nonempty : all.Nonempty := ⟨⊥,mem_filter.mpr ⟨mem_univ _,by simpa using (show 1≤k by omega)⟩⟩
  obtain ⟨H,hh,maxH⟩ := exists_max_image all (fun H : AddSubgroup G => Nat.card H) nonempty
  have sz : Nat.card H≤k := (mem_filter.mp hh).2
  have hp := Nat.card_pos (α:=H)
  have quotient := H.card_eq_card_quotient_mul_card_addSubgroup
  have qc : 1 < Fintype.card (G ⧸ H) := by
    by_contra! tiny
    have qt : Nat.card (G ⧸ H) ≤ 1 := by simpa [Nat.card_eq_fintype_card] using tiny
    have le : Nat.card G ≤ k := quotient.trans_le ((Nat.mul_le_mul_right _ qt).trans (by simpa using sz))
    exact room.not_ge (by simpa [Nat.card_eq_fintype_card] using le)
  let _ : Nontrivial (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mp qc
  obtain ⟨e,ne⟩ := exists_ne (0:G ⧸ H)
  have oe : 1 < addOrderOf e := by
    have p := addOrderOf_pos e
    have neq : addOrderOf e ≠ 1 := fun h => ne (AddMonoid.addOrderOf_eq_one_iff.mp h)
    omega
  let K := (AddSubgroup.zmultiples e).comap (QuotientAddGroup.mk' H)
  have kc : Nat.card K = Nat.card H * addOrderOf e := by
    dsimp only [K];rw [comap_card,Nat.card_zmultiples]
  refine ⟨H,e,sz,?_⟩
  by_contra! bad
  have member : K∈all := mem_filter.mpr ⟨mem_univ _,kc.trans_le bad⟩
  have cmp := maxH K member
  change Nat.card K ≤ Nat.card H at cmp
  rw [kc] at cmp
  have lt : Nat.card H*1 < Nat.card H*addOrderOf e := Nat.mul_lt_mul_of_pos_left oe hp
  omega

#print axioms exists_direction

end Green39BlockDirection
