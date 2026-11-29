import Green51SixteenModels
import Green51LocalizedOddSumTest

/-! # Five examples attaining the exact seven-term representation counts -/

open Finset Green50Downsets Green51PairedTypes Green51TenDimensions
open scoped Classical Pointwise
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem deletion_safe {B : Finset G} (bs : B.card=16) (free : ¬FlatAt B 0) {x : G} (mem : x∈B) :
    ¬∃p,FlatAt (B.erase x) p := by
  rintro ⟨p,h⟩
  have linear : ¬FlatAt (B.erase x) 0 := fun ⟨V,k,inside⟩ =>
    free ⟨V,k,fun _ hz => add_subset_add (erase_subset _ _) (erase_subset _ _) (inside hz)⟩
  obtain ⟨T,sub,sz,_⟩ := sixteen_relation linear h
  have c := card_le_card sub
  rw [card_erase_of_mem mem,bs,sz] at c
  omega

private theorem no_short {B : Finset G} (bs : B.card=16) (free : ¬FlatAt B 0) {x : G} (mem : x∈B)
    {j : ℕ} (which : j=3 ∨ j=5) : representations (B.erase x) j x=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T h
  obtain ⟨m,z⟩ := mem_filter.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  have fresh : x∉T := fun inT => notMem_erase x B (sub inT)
  apply free
  apply (flat_zero _).mpr
  apply (Green51SparseDimensions.linear_three_iff B (by omega)).mpr
  refine ⟨insert x T,insert_subset mem (sub.trans (erase_subset _ _)),?_,?_⟩
  · rw [card_insert_of_notMem fresh,sz];omega
  · rw [sum_insert fresh,z,ZModModule.add_self]

/-- Puncturing the five sixteen-point models realizes each marked representation count. -/
theorem five_ranks (k : Fin 5) :
    ∃ (A : Finset (Cube (10+k.val))) (x : Cube (10+k.val)), x∉A ∧ A.card=15 ∧ (¬∃p,FlatAt A p) ∧
      representations A 3 x=∅ ∧ representations A 5 x=∅ ∧
      (representations A 7 x).card+1=2^(4-k.val) ∧ ((∃p,FlatAt (insert x A) p) ↔ k.val≤1) := by
  let B := Green51SixteenModels.model k
  obtain ⟨size,total,free,d⟩ := Green51SixteenModels.representatives k
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by change 0<(Green51SixteenModels.model k).card;omega)
  refine ⟨B.erase x,x,notMem_erase x B,by rw [card_erase_of_mem hx,size],deletion_safe size free hx,
    no_short size free hx (Or.inl rfl),no_short size free hx (Or.inr rfl),?_,?_⟩
  · have val := marked_multiplicity size free total hx
    rw [d] at val
    exact (show 14-(10+k.val)=4-k.val by omega) ▸ val
  · rw [insert_erase hx,sixteen_iff_seven size free total hx]
    have val := marked_multiplicity size free total hx
    rw [d] at val
    constructor
    · intro many
      by_contra! hi
      have low := Nat.pow_le_pow_right (by decide : 0<2) (show 14-(10+k.val)≤2 by omega)
      omega
    · intro low
      have hi := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤14-(10+k.val) by omega)
      omega

end Green51SaturationBounds
#print axioms Green51SaturationBounds.five_ranks
