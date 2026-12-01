import Erdos722ResidualQuartetForcing

/-! Recover the triples through both poles and the residual quartet search
from the pure quintets alone. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def groups (P : Finset (Finset X)) : Finset (Finset X) :=
  univ.filter fun G ↦ G.card=3 ∧ uncovered P G ∧ ∃ A⊆G,A.card=2 ∧ (neighbours P A).card=1

theorem group_spec {P : Finset (Finset X)} {G : Finset X} :
    G∈groups P ↔ G.card=3 ∧ uncovered P G ∧ ∃ A⊆G,A.card=2 ∧ (neighbours P A).card=1 := by
  simp [groups]

omit [Fintype X] in
theorem one_extra {A T : Finset X} (sub : A⊆T) (size : T.card=A.card+1) :
    ∃ x : X,x∉A ∧ T=insert x A := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ A).card=1 by rw [card_sdiff_of_subset sub,size];omega)
  have out := (mem_sdiff.mp (hx ▸ mem_singleton_self x : x∈T \ A)).2
  exact ⟨x,out,by rw [←sdiff_union_of_subset sub,hx,singleton_union]⟩

theorem recover_groups {D : Finset (Finset X)} (rows : UncolouredRows D) :
    groups (quintets D)=D.filter fun B ↦ B.card=3 := by
  ext G
  rw [group_spec,mem_filter]
  constructor
  · rintro ⟨g,free,A,ag,size,one⟩
    have degree := neighbour_degree rows size
    have has : inGroup D A := by by_contra h;simp [h,one] at degree
    obtain ⟨H,hh,h,ah⟩ := has
    obtain ⟨x,out,eq⟩ := one_extra ag (by omega)
    have nx : x∈neighbours (quintets D) A := mem_filter.mpr ⟨mem_univ _,out,eq ▸ free⟩
    rw [group_neighbours rows size hh h ah] at nx
    have gh : G⊆H := eq ▸ insert_subset (mem_sdiff.mp nx).1 ah
    exact ⟨(eq_of_subset_of_card_le gh (by omega)) ▸ hh,g⟩
  · rintro ⟨hg,g⟩
    obtain ⟨A,ag,size⟩ := exists_subset_card_eq (s:=G) (n:=2) (by omega)
    have has : inGroup D A := ⟨G,hg,g,ag⟩
    exact ⟨g,(row_small_iff rows g hg Subset.rfl).mpr (by omega),A,ag,size,by simpa [has] using neighbour_degree rows size⟩

def Candidate (P : Finset (Finset X)) (Q : Finset X) : Prop :=
  Q.card=4 ∧ (∀ A⊆Q,A.card=2 → ¬inGroup (groups P) A) ∧
    ∀ T⊆Q,T.card=3 → uncovered P T ∧ T∉groups P

structure PureData (P : Finset (Finset X)) : Prop where
  fives : ∀ B∈P,B.card=5
  packing : ∀ T : Finset X,T.card=3 → ∀ B∈P, T⊆B → ∀ C∈P,T⊆C → B=C
  partition : ∀ A : Finset X,A.card=1 → ∃! G,G∈groups P ∧ A⊆G
  degrees : ∀ A : Finset X,A.card=2 → (neighbours P A).card=if inGroup (groups P) A then 1 else 4

structure QuartetCover (P S : Finset (Finset X)) (c : Finset X → Bool) : Prop where
  candidates : ∀ Q∈S,Candidate P Q
  cover : ∀ T : Finset X,T.card=3 → uncovered P T → T∉groups P → ∃! Q,Q∈S ∧ T⊆Q
  forced : ∀ Q∈S,∀ A⊆Q,A.card=2 → mate P A Q∈S ∧ c (mate P A Q)≠c Q

theorem group_pair_iff {D : Finset (Finset X)} (rows : UncolouredRows D) (A : Finset X) :
    inGroup (groups (quintets D)) A ↔ inGroup D A := by
  rw [recover_groups rows]
  constructor
  · rintro ⟨G,mem,c,sub⟩
    exact ⟨G,(mem_filter.mp mem).1,c,sub⟩
  · rintro ⟨G,mem,c,sub⟩
    exact ⟨G,mem_filter.mpr ⟨mem,c⟩,c,sub⟩

theorem extract_pure {D : Finset (Finset X)} (rows : UncolouredRows D) : PureData (quintets D) := by
  constructor
  · exact fun _ h ↦ (mem_filter.mp h).2
  · intro T ht B hb sub C hc incl
    exact (rows.triples T ht).unique ⟨(mem_filter.mp hb).1,sub⟩ ⟨(mem_filter.mp hc).1,incl⟩
  · intro A size
    rw [recover_groups rows]
    apply (existsUnique_congr (fun G ↦ ?_)).mp (rows.points A size)
    simp only [mem_filter]
    tauto
  · intro A size
    rw [group_pair_iff rows A]
    exact neighbour_degree rows size

theorem extract_cover {D : Finset (Finset X)} {c : Finset X → Bool}
    (rows : UncolouredRows D) (col : ProperColour D c) :
    QuartetCover (quintets D) (D.filter fun Q ↦ Q.card=4) c := by
  constructor
  · intro Q hQ
    obtain ⟨hq,four⟩ := mem_filter.mp hQ
    refine ⟨four,?_,?_⟩
    · intro A sub size has
      have deg := rows.degrees A size
      rw [if_pos ((group_pair_iff rows A).mp has)] at deg
      have mem : Q∈quartets D A := mem_filter.mpr ⟨hq,four,sub⟩
      rw [card_eq_zero.mp deg] at mem
      exact notMem_empty _ mem
    · intro T sub size
      refine ⟨(row_small_iff rows size hq sub).mpr (by omega),?_⟩
      rw [recover_groups rows]
      intro mem
      have eq := (rows.triples T size).unique ⟨(mem_filter.mp mem).1,Subset.rfl⟩ ⟨hq,sub⟩
      grind
  · intro T ht free nonGroup
    obtain ⟨B,⟨hb,sub⟩,uniq⟩ := rows.triples T ht
    have nf := (row_small_iff rows ht hb sub).mp free
    have ng : B.card≠3 := by
      intro g
      have eq := eq_of_subset_of_card_le sub (by omega)
      exact nonGroup (eq ▸ recover_groups rows ▸ mem_filter.mpr ⟨hb,g⟩)
    have four : B.card=4 := (rows.sizes B hb).resolve_left ng |>.resolve_right nf
    exact ⟨B,⟨mem_filter.mpr ⟨hb,four⟩,sub⟩,fun C h ↦ uniq C ⟨(mem_filter.mp h.1).1,h.2⟩⟩
  · intro Q hq A sub size
    obtain ⟨mem,four⟩ := mem_filter.mp hq
    have q : Q∈quartets D A := mem_filter.mpr ⟨mem,four,sub⟩
    obtain ⟨R,ne,both,eq⟩ := required_mate rows size q
    rw [eq]
    have r : R∈quartets D A := by simp [both]
    obtain ⟨hr,fourR,_⟩ := mem_filter.mp r
    exact ⟨mem_filter.mpr ⟨hr,fourR⟩,fun e ↦ ne (col A size r q e)⟩

#print axioms groups
#print axioms group_spec
#print axioms one_extra
#print axioms recover_groups
#print axioms Candidate
#print axioms PureData
#print axioms QuartetCover
#print axioms group_pair_iff
#print axioms extract_pure
#print axioms extract_cover
end
end Erdos722.FortyOneCompletion
