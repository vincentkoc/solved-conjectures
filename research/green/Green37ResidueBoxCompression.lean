import Mathlib

/-! # Comparing unions of residue boxes one coordinate at a time -/

open Finset
open scoped Classical

namespace Green37ResidueBoxCompression

variable {I X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Comparison for every subfamily lets other coordinates select the relevant indices. -/
def Dominated (A : I → Finset X) (B : I → Finset Y) : Prop :=
  ∀ S : Finset I, (S.biUnion A).card ≤ (S.biUnion B).card

theorem chain (A : I → Finset X) (B : I → Finset Y)
    (nested : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) (size : ∀ i, (A i).card ≤ (B i).card) :
    Dominated A B := by
  classical
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨i,hi,maximal⟩ := S.exists_max_image (fun j => (A j).card) ne
  have included : S.biUnion A ⊆ A i := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    rcases nested j i with s | s
    · exact s xj
    · exact (eq_of_subset_of_card_le s (maximal j hj)) ▸ xj
  have inside : B i ⊆ S.biUnion B := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  exact (card_le_card included).trans ((size i).trans (card_le_card inside))

theorem fibres (S : Finset I) (A : I → Finset X) (D : I → Finset Z) :
    (S.biUnion (fun i => A i ×ˢ D i)).card =
      ∑ z∈S.biUnion D, ((S.filter fun i => z∈D i).biUnion A).card := by
  classical
  let U := S.biUnion (fun i => A i ×ˢ D i)
  have cover : ∀ v∈U, v.2∈S.biUnion D := by
    intro v hv
    obtain ⟨i,hi,ok⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,hi,(mem_product.mp ok).2⟩
  refine (card_eq_sum_card_fiberwise (f:=Prod.snd) cover).trans (sum_congr rfl ?_)
  intro z _
  let F := (S.filter fun i => z∈D i).biUnion A
  have eq : U.filter (fun v => v.2=z)=F.image (fun x => (x,z)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hit,hz⟩ := mem_filter.mp hv
      obtain ⟨i,hi,w⟩ := mem_biUnion.mp hit
      obtain ⟨hx,hd⟩ := mem_product.mp w
      exact mem_image.mpr ⟨v.1,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hz ▸ hd⟩,hx⟩,
        Prod.ext rfl hz.symm⟩
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,w⟩ := mem_biUnion.mp hx
      obtain ⟨si,zi⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,si,mem_product.mpr ⟨w,zi⟩⟩,rfl⟩
  exact (congrArg Finset.card eq).trans (card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e))

theorem extend_right {A : I → Finset X} {B : I → Finset Y} (h : Dominated A B) (D : I → Finset Z) :
    Dominated (fun i => A i ×ˢ D i) (fun i => B i ×ˢ D i) := by
  classical
  intro S
  rw [fibres,fibres]
  exact sum_le_sum (fun z _ => h (S.filter fun i => z∈D i))

theorem swap (S : Finset I) (A : I → Finset X) (D : I → Finset Z) :
    (S.biUnion (fun i => A i ×ˢ D i)).card=(S.biUnion (fun i => D i ×ˢ A i)).card := by
  classical
  let U := S.biUnion (fun i => A i ×ˢ D i)
  have eq : U.image Prod.swap=S.biUnion (fun i => D i ×ˢ A i) := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,w⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨(mem_product.mp w).2,(mem_product.mp w).1⟩⟩
    · intro h
      obtain ⟨i,hi,w⟩ := mem_biUnion.mp h
      obtain ⟨hd,ha⟩ := mem_product.mp w
      exact mem_image.mpr ⟨v.swap,mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨ha,hd⟩⟩,Prod.swap_swap _⟩
  exact (card_image_of_injective U (Equiv.prodComm X Z).injective).symm.trans (congrArg Finset.card eq)

theorem product {W : Type*} [DecidableEq W] {A : I → Finset X} {B : I → Finset Y}
    {C : I → Finset Z} {D : I → Finset W} (x : Dominated A B) (y : Dominated C D) :
    Dominated (fun i => A i ×ˢ C i) (fun i => B i ×ˢ D i) := by
  intro S
  exact (extend_right x C S).trans ((swap S B C).le.trans
    ((extend_right y B S).trans (swap S D B).le))

#print axioms chain
#print axioms fibres
#print axioms extend_right
#print axioms swap
#print axioms product

end Green37ResidueBoxCompression
