import Green51PrescribedDirectionEdits

/-! # Adjoining a forbidden-sum-free piece by a common translation -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51MaskLift

variable {V : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]

theorem adjoin_piece (two : ∀ v : V,v+v=0) (D B P : Finset V)
    (safe : Disjoint (B+B) D) (piece : Disjoint (P+P) D)
    (room : D.card * B.card * P.card < Fintype.card V) :
    ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card+P.card ∧ Disjoint (C+C) D ∧ P+P ⊆ C+C := by
  let bad := (D+B)+P
  have cap : bad.card < Fintype.card V := Finset.card_add_le.trans_lt
    ((Nat.mul_le_mul_right P.card Finset.card_add_le).trans_lt room)
  obtain ⟨w,clean⟩ : ∃ w : V,w ∉ bad := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ] at cap
    omega
  let R := P.image fun p => p+w
  let C := B ∪ R
  have cross {p b : V} (hp : p ∈ P) (hb : b ∈ B) : (p+w)+b ∉ D := by
    intro hd
    have h := add_mem_add (add_mem_add hd hb) hp
    have cancel : (p+w+b+b)+p=w := by
      rw [add_assoc (p+w) b b,two,add_zero,add_comm p w,add_assoc,two,add_zero]
    exact clean (cancel ▸ h)
  refine ⟨C,subset_union_left,(card_union_le _ _).trans (Nat.add_le_add_left card_image_le _),?_,?_⟩
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    rcases mem_union.mp ha with wa|pa <;> rcases mem_union.mp hb with wb|pb
    · exact disjoint_left.mp safe (add_mem_add wa wb)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp pb
      simpa only [add_comm a (p+w)] using cross hp wa
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp pa
      exact cross hp wb
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp pa
      obtain ⟨q,hq,rfl⟩ := mem_image.mp pb
      rw [add_add_add_comm p w q w,two,add_zero]
      exact disjoint_left.mp piece (add_mem_add hp hq)
  · intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ hp),_,mem_union_right _ (mem_image_of_mem _ hq),by
      rw [add_add_add_comm,two,add_zero]⟩

end Green51MaskLift

#print axioms Green51MaskLift.adjoin_piece
