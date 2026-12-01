import Erdos722TwoPoleTripleCompletion

/-! An uncoloured 39-point criterion for the existence question S(3,5,41).
The two missing poles are recovered by a proper two-colouring of the quartets. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def quartets (D : Finset (Finset X)) (A : Finset X) := D.filter fun B ↦ B.card=4 ∧ A⊆B

def inGroup (D : Finset (Finset X)) (A : Finset X) := ∃ B∈D,B.card=3 ∧ A⊆B

structure UncolouredRows (D : Finset (Finset X)) : Prop where
  sizes : ∀ B∈D,B.card=3 ∨ B.card=4 ∨ B.card=5
  triples : ∀ A : Finset X,A.card=3 → ∃! B,B∈D ∧ A⊆B
  points : ∀ A : Finset X,A.card=1 → ∃! B,B∈D ∧ A⊆B ∧ B.card=3
  degrees : ∀ A : Finset X,A.card=2 → (quartets D A).card=if inGroup D A then 0 else 2

def ProperColour (D : Finset (Finset X)) (c : Finset X → Bool) :=
  ∀ A : Finset X,A.card=2 → Set.InjOn c (quartets D A : Set (Finset X))

omit [DecidableEq X] in
theorem two_colours {A : Finset X} (c : X → Bool) :
    (∀ b,∃! x,x∈A ∧ c x=b) ↔ A.card=2 ∧ Set.InjOn c A := by
  constructor
  · intro unique
    have inj : Set.InjOn c A := fun x hx y hy eq ↦ (unique (c y)).unique ⟨hx,eq⟩ ⟨hy,rfl⟩
    have all : A.image c=univ := eq_univ_of_forall fun b ↦ by
      obtain ⟨x,h,_⟩ := unique b
      exact mem_image.mpr ⟨x,h.1,h.2⟩
    refine ⟨?_,inj⟩
    rw [←card_image_of_injOn inj,all,card_univ,Fintype.card_bool]
  · rintro ⟨size,inj⟩ b
    have all := eq_univ_of_card (A.image c) (by simpa only [card_image_of_injOn inj,Fintype.card_bool] using size)
    obtain ⟨x,hx,eq⟩ := mem_image.mp (all ▸ mem_univ b : b∈A.image c)
    exact ⟨x,⟨hx,eq⟩,fun y hy ↦ inj hy.1 hx (hy.2.trans eq.symm)⟩

theorem no_group_row {D : Finset (Finset X)} {A B : Finset X} {c : Finset X → Bool} {b : Bool}
    (none : ¬inGroup D A) :
    (B∈D ∧ A⊆B ∧ (B.card=3 ∨ B.card=4 ∧ c B=b)) ↔ B∈quartets D A ∧ c B=b := by
  constructor
  · rintro ⟨hb,sub,g|⟨q,col⟩⟩
    · exact (none ⟨B,hb,g,sub⟩).elim
    · exact ⟨mem_filter.mpr ⟨hb,q,sub⟩,col⟩
  · rintro ⟨hq,col⟩
    obtain ⟨hb,q,sub⟩ := mem_filter.mp hq
    exact ⟨hb,sub,Or.inr ⟨q,col⟩⟩

theorem group_excludes_quartets {D : Finset (Finset X)} {c : Finset X → Bool} (rows : LabelledRows D c)
    {A : Finset X} (size : A.card=2) (has : inGroup D A) : quartets D A=∅ := by
  obtain ⟨G,mem,g,sub⟩ := has
  apply eq_empty_iff_forall_notMem.mpr
  intro Q h
  obtain ⟨hq,q,inc⟩ := mem_filter.mp h
  have eq := (rows.pairs A (c Q) size).unique ⟨hq,inc,Or.inr ⟨q,rfl⟩⟩ ⟨mem,sub,Or.inl g⟩
  grind

theorem uncolour {D : Finset (Finset X)} {c : Finset X → Bool} (rows : LabelledRows D c) :
    UncolouredRows D ∧ ProperColour D c := by
  have absent (A : Finset X) (size : A.card=2) (none : ¬inGroup D A) :
      (quartets D A).card=2 ∧ Set.InjOn c (quartets D A : Set (Finset X)) := by
    apply (two_colours c).mp
    intro b
    exact (existsUnique_congr (fun _ ↦ no_group_row none)).mp (rows.pairs A b size)
  constructor
  · refine ⟨rows.sizes,rows.triples,rows.points,fun A size ↦ ?_⟩
    by_cases has : inGroup D A
    · simp [has,group_excludes_quartets rows size has]
    · simp [has,(absent A size has).1]
  · intro A size
    by_cases has : inGroup D A
    · simp [group_excludes_quartets rows size has]
    · exact (absent A size has).2

theorem recolour {D : Finset (Finset X)} {c : Finset X → Bool} (rows : UncolouredRows D) (colour : ProperColour D c) :
    LabelledRows D c := by
  refine ⟨rows.sizes,rows.triples,?_,rows.points⟩
  intro A b size
  have deg := rows.degrees A size
  by_cases has : inGroup D A
  · rw [if_pos has] at deg
    obtain ⟨G,hG,g,sub⟩ := has
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
    refine ⟨G,⟨hG,sub,Or.inl g⟩,?_⟩
    rintro B ⟨hb,ab,hcard|⟨four,_⟩⟩
    · exact (rows.points {x} (card_singleton _)).unique
        ⟨hb,singleton_subset_iff.mpr (ab hx),hcard⟩ ⟨hG,singleton_subset_iff.mpr (sub hx),g⟩
    · have mem : B∈quartets D A := mem_filter.mpr ⟨hb,four,ab⟩
      rw [card_eq_zero.mp deg] at mem
      exact (notMem_empty _ mem).elim
  · rw [if_neg has] at deg
    exact (existsUnique_congr (fun _ ↦ no_group_row has)).mpr ((two_colours c).mpr ⟨deg,colour A size⟩ b)

theorem two_pole_iff :
    (∃ H : Finset (Finset (X ⊕ Bool)),H.IsBlockDesign 3 5) ↔
    ∃ D : Finset (Finset X),UncolouredRows D ∧ ∃ c,ProperColour D c := by
  rw [design_iff_labelled_rows]
  constructor
  · rintro ⟨D,c,rows⟩
    exact ⟨D,(uncolour rows).1,c,(uncolour rows).2⟩
  · rintro ⟨D,rows,c,col⟩
    exact ⟨D,c,recolour rows col⟩

#print axioms quartets
#print axioms inGroup
#print axioms UncolouredRows
#print axioms ProperColour
#print axioms two_colours
#print axioms no_group_row
#print axioms group_excludes_quartets
#print axioms uncolour
#print axioms recolour
#print axioms two_pole_iff
end
end Erdos722.FortyOneCompletion
