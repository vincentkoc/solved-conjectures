import Mathlib

/-! # Restoring missing sums using points of the original input -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green51SparseExtraction

variable {G : Type*} [Add G] [DecidableEq G]

theorem adjoin_witnesses (A B : Finset G) (sub : B⊆A) (D : Finset G) (cover : D⊆A+A) :
    ∃ C,B⊆C ∧ C⊆A ∧ D⊆C+C ∧ C.card ≤ B.card+2*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,sub,empty_subset _,by simp⟩
  | @insert z D out ih =>
    obtain ⟨C,inc,inA,covered,sz⟩ := ih (fun x hx => cover (mem_insert_of_mem hx))
    obtain ⟨x,hx,y,hy,xy⟩ := mem_add.mp (cover (mem_insert_self ..))
    let C' := insert x (insert y C)
    have bigger : C ⊆ C' := fun a ha => mem_insert_of_mem (mem_insert_of_mem ha)
    have size : C'.card ≤ C.card+2 :=
      (card_insert_le ..).trans (by have h := card_insert_le y C;omega)
    refine ⟨C',inc.trans bigger,insert_subset hx (insert_subset hy inA),?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|old
      · exact mem_add.mpr ⟨x,mem_insert_self ..,y,mem_insert_of_mem (mem_insert_self ..),xy⟩
      · obtain ⟨u,i,v,j,eq⟩ := mem_add.mp (covered old)
        exact mem_add.mpr ⟨u,bigger i,v,bigger j,eq⟩
    · rw [card_insert_of_notMem out]
      omega

theorem repair_missing (A B D : Finset G) (sub : B⊆A) (cover : D⊆A+A) :
    ∃ C ⊆ A,D⊆C+C ∧ C.card ≤ B.card+2*(D\(B+B)).card := by
  obtain ⟨C,big,inA,fixed,sz⟩ := adjoin_witnesses A B sub (D\(B+B)) (fun _ hz => cover (mem_sdiff.mp hz).1)
  refine ⟨C,inA,?_,sz⟩
  intro z hz
  by_cases old : z∈B+B
  · obtain ⟨u,i,v,j,eq⟩ := mem_add.mp old
    exact mem_add.mpr ⟨u,big i,v,big j,eq⟩
  · exact fixed (mem_sdiff.mpr ⟨hz,old⟩)

end Green51SparseExtraction

#print axioms Green51SparseExtraction.adjoin_witnesses
#print axioms Green51SparseExtraction.repair_missing
