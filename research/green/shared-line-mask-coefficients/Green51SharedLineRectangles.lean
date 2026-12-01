import Green51SelectableSparseSlopes

/-! # A shared summand set for a family of translated lines -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators

namespace Green51SharedLines

variable {K V I : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [DecidableEq V] [Fintype I]

def smallSide (F : K →+ V) (o : I → V) (t : I → K) (s : K) (B : Finset K) (i : I) :
    Finset V := B.image fun b => o i+F (t i+s*b)

def frame (F : K →+ V) (o : I → V) (t : I → K) (s : K) (A B : Finset K) : Finset V :=
  A.image (fun a => F (s*a)) ∪ univ.biUnion (smallSide F o t s B)

theorem frame_card (F : K →+ V) (o : I → V) (t : I → K) (s : K) (A B : Finset K) :
    (frame F o t s A B).card ≤ A.card+Fintype.card I*B.card := by
  classical
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  calc _ ≤ ∑ i : I,(smallSide F o t s B i).card := card_biUnion_le
       _ ≤ ∑ _i : I,B.card := sum_le_sum fun i _ => card_image_le
       _ = _ := by simp

theorem represent [Fintype K] (F : K →+ V) (o : I → V) (t : I → K) {s : K} (hs : s≠0)
    {A B : Finset K} (full : A+B=univ) (i : I) (x : K) :
    ∃ a ∈ A,∃ b ∈ B,F (s*a)+(o i+F (t i+s*b))=o i+F x := by
  obtain ⟨a,ha,b,hb,add⟩ := mem_add.mp (show (x-t i)/s ∈ A+B by rw [full];exact mem_univ _)
  refine ⟨a,ha,b,hb,?_⟩
  have eq : s*(a+b)=x-t i := by rw [add,mul_div_cancel₀ _ hs]
  have xy : s*a+(t i+s*b)=x := by linear_combination eq
  calc _ = o i+(F (s*a)+F (t i+s*b)) := by abel
       _ = o i+F x := by rw [←F.map_add,xy]

theorem cover [Fintype K] (F : K →+ V) (o : I → V) (t : I → K) {s : K} (hs : s≠0)
    {A B : Finset K} (full : A+B=univ) (i : I) (x : K) :
    o i+F x ∈ frame F o t s A B+frame F o t s A B := by
  classical
  obtain ⟨a,ha,b,hb,pair⟩ := represent F o t hs full i x
  apply mem_add.mpr
  exact ⟨_,mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩),_,mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩),pair⟩

end Green51SharedLines

#print axioms Green51SharedLines.frame_card
#print axioms Green51SharedLines.represent
#print axioms Green51SharedLines.cover
