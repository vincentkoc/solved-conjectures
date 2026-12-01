import Erdos722FortyOneCompletionCriterion

/-! A pure quintet packing determines the groups and the partner of every selected
quartet at each of its six pairs. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def quintets (D : Finset (Finset X)) := D.filter fun B ↦ B.card=5

def uncovered (P : Finset (Finset X)) (T : Finset X) := ¬∃ B∈P,T⊆B

def neighbours (P : Finset (Finset X)) (A : Finset X) :=
  univ.filter fun x ↦ x∉A ∧ uncovered P (insert x A)

def mate (P : Finset (Finset X)) (A Q : Finset X) := A ∪ (neighbours P A \ Q)

omit [Fintype X] in
theorem row_small_iff {D : Finset (Finset X)} (rows : UncolouredRows D)
    {T B : Finset X} (ht : T.card=3) (hb : B∈D) (sub : T⊆B) :
    uncovered (quintets D) T ↔ B.card≠5 := by
  constructor
  · exact fun h eq ↦ h ⟨B,mem_filter.mpr ⟨hb,eq⟩,sub⟩
  · rintro ne ⟨C,hc,tc⟩
    obtain ⟨mem,five⟩ := mem_filter.mp hc
    exact ne ((rows.triples T ht).unique ⟨hb,sub⟩ ⟨mem,tc⟩ ▸ five)

omit [Fintype X] in
theorem same_group {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A G H : Finset X} (size : A.card=2) (hg : G∈D) (g : G.card=3) (ag : A⊆G)
    (hh : H∈D) (h : H.card=3) (ah : A⊆H) : G=H := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  exact (rows.points {x} (card_singleton x)).unique
    ⟨hg,singleton_subset_iff.mpr (ag hx),g⟩ ⟨hh,singleton_subset_iff.mpr (ah hx),h⟩

theorem group_neighbours {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A G : Finset X} (size : A.card=2) (mem : G∈D) (g : G.card=3) (ag : A⊆G) :
    neighbours (quintets D) A=G \ A := by
  have has : inGroup D A := ⟨G,mem,g,ag⟩
  have empty : quartets D A=∅ := card_eq_zero.mp (by simpa [has] using rows.degrees A size)
  ext x
  simp only [neighbours,mem_filter,mem_univ,true_and,mem_sdiff]
  constructor
  · rintro ⟨out,free⟩
    have ht : (insert x A).card=3 := by simp [out,size]
    obtain ⟨B,⟨hb,sub⟩,_⟩ := rows.triples _ ht
    have apart := (row_small_iff rows ht hb sub).mp free
    have ab := (subset_insert x A).trans sub
    rcases rows.sizes B hb with three|four|five
    · have eq := same_group rows size hb three ab mem g ag
      exact ⟨eq ▸ sub (mem_insert_self x A),out⟩
    · have hq : B∈quartets D A := mem_filter.mpr ⟨hb,four,ab⟩
      simp [empty] at hq
    · exact (apart five).elim
  · rintro ⟨hx,out⟩
    have ht : (insert x A).card=3 := by simp [out,size]
    exact ⟨out,(row_small_iff rows ht mem (insert_subset hx ag)).mpr (by omega)⟩

theorem external_neighbours {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A U V : Finset X} (size : A.card=2) (none : ¬inGroup D A) (ne : U≠V)
    (pair : quartets D A={U,V}) :
    neighbours (quintets D) A=(U \ A) ∪ (V \ A) ∧ Disjoint (U \ A) (V \ A) := by
  have hu : U∈quartets D A := by simp [pair]
  have hv : V∈quartets D A := by simp [pair]
  obtain ⟨u,fourU,au⟩ := mem_filter.mp hu
  obtain ⟨v,fourV,av⟩ := mem_filter.mp hv
  constructor
  · ext x
    simp only [neighbours,mem_filter,mem_univ,true_and,mem_union,mem_sdiff]
    constructor
    · rintro ⟨out,free⟩
      have ht : (insert x A).card=3 := by simp [out,size]
      obtain ⟨B,⟨hb,sub⟩,_⟩ := rows.triples _ ht
      have apart := (row_small_iff rows ht hb sub).mp free
      have ab := (subset_insert x A).trans sub
      have four : B.card=4 := (rows.sizes B hb).resolve_left (fun g ↦ none ⟨B,hb,g,ab⟩) |>.resolve_right apart
      have mem : B∈quartets D A := mem_filter.mpr ⟨hb,four,ab⟩
      have cases : B=U ∨ B=V := by simpa [pair] using mem
      have hx := sub (mem_insert_self x A)
      grind
    · rintro (⟨hx,out⟩|⟨hx,out⟩)
      · exact ⟨out,(row_small_iff rows (by simp [out,size]) u (insert_subset hx au)).mpr (by omega)⟩
      · exact ⟨out,(row_small_iff rows (by simp [out,size]) v (insert_subset hx av)).mpr (by omega)⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have ht : (insert x A).card=3 := by simp [out,size]
    exact ne ((rows.triples _ ht).unique ⟨u,insert_subset xu au⟩ ⟨v,insert_subset (mem_sdiff.mp hy).1 av⟩)

omit [Fintype X] in
theorem external_pair {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A : Finset X} (size : A.card=2) (none : ¬inGroup D A) :
    ∃ U V : Finset X,U≠V ∧ quartets D A={U,V} :=
  card_eq_two.mp (by simpa [none] using rows.degrees A size)

theorem neighbour_degree {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A : Finset X} (size : A.card=2) :
    (neighbours (quintets D) A).card=if inGroup D A then 1 else 4 := by
  by_cases has : inGroup D A
  · obtain ⟨G,hg,g,sub⟩ := has
    rw [if_pos (show inGroup D A from ⟨G,hg,g,sub⟩),group_neighbours rows size hg g sub,card_sdiff_of_subset sub,g,size]
  · obtain ⟨U,V,ne,pair⟩ := external_pair rows size has
    obtain ⟨eq,disj⟩ := external_neighbours rows size has ne pair
    have hu : U∈quartets D A := by simp [pair]
    have hv : V∈quartets D A := by simp [pair]
    obtain ⟨_,u,au⟩ := mem_filter.mp hu
    obtain ⟨_,v,av⟩ := mem_filter.mp hv
    rw [if_neg has,eq,card_union_of_disjoint disj,card_sdiff_of_subset au,card_sdiff_of_subset av,u,v,size]

theorem required_mate {D : Finset (Finset X)} (rows : UncolouredRows D)
    {A Q : Finset X} (size : A.card=2) (hq : Q∈quartets D A) :
    ∃ R : Finset X,R≠Q ∧ quartets D A={Q,R} ∧ mate (quintets D) A Q=R := by
  have none : ¬inGroup D A := by
    intro has
    have empty : quartets D A=∅ := card_eq_zero.mp (by simpa [has] using rows.degrees A size)
    simp [empty] at hq
  obtain ⟨U,V,ne,pair⟩ := external_pair rows size none
  have orient : ∃ R : Finset X,Q≠R ∧ quartets D A={Q,R} := by
    rcases (show Q=U ∨ Q=V by simpa [pair] using hq) with rfl|rfl
    · exact ⟨V,ne,pair⟩
    · exact ⟨U,ne.symm,pair.trans (pair_comm U Q)⟩
  obtain ⟨R,neq,both⟩ := orient
  obtain ⟨eq,disj⟩ := external_neighbours rows size none neq both
  have hr : R∈quartets D A := by simp [both]
  have ar := (mem_filter.mp hr).2.2
  refine ⟨R,neq.symm,both,?_⟩
  ext x
  simp only [mate,eq,mem_union,mem_sdiff]
  have separate (xq : x∈Q) (out : x∉A) (xr : x∈R) : False :=
    disjoint_left.mp disj (mem_sdiff.mpr ⟨xq,out⟩) (mem_sdiff.mpr ⟨xr,out⟩)
  have inc := (show x∈A → x∈R from fun hx ↦ ar hx)
  tauto

#print axioms quintets
#print axioms uncovered
#print axioms neighbours
#print axioms mate
#print axioms row_small_iff
#print axioms same_group
#print axioms group_neighbours
#print axioms external_neighbours
#print axioms external_pair
#print axioms neighbour_degree
#print axioms required_mate
end
end Erdos722.FortyOneCompletion
