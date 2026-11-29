import Green51ShatteredCubeDefect

/-! # Families attaining the coordinate-cube defect -/

open Finset
open scoped FinsetFamily symmDiff
namespace Green51Shattering
variable {ι : Type*} [DecidableEq ι]

/-- Add a marker exactly to those subsets containing all the prescribed directions. -/
def marked (U T : Finset ι) (a : ι) : Finset (Finset ι) :=
  U.powerset.image fun x => if T ⊆ x then insert a x else x

private theorem tag_erase {a : ι} {U T x : Finset ι} (fresh : a ∉ U) (sub : x ⊆ U) :
    (if T ⊆ x then insert a x else x).erase a = x := by
  have notMem : a ∉ x := fun hx => fresh (sub hx)
  split <;> simp [notMem]

theorem marked_card {a : ι} {U T : Finset ι} (fresh : a ∉ U) :
    (marked U T a).card = 2^U.card := by
  rw [marked,card_image_of_injOn,card_powerset]
  intro x hx y hy eq
  have h := congrArg (fun t : Finset ι => t.erase a) eq
  simpa only [tag_erase fresh (mem_powerset.mp hx),tag_erase fresh (mem_powerset.mp hy)] using h

private theorem marker_forces {U T : Finset ι} {a : ι} (fresh : a ∉ U) {s : Finset ι}
    (hs : s ∈ marked U T a) (tag : a ∈ s) : T ⊆ s := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  by_cases h : T ⊆ x
  · simpa [h] using h.trans (subset_insert a x)
  · exfalso
    exact fresh ((mem_powerset.mp hx) (by simpa [h] using tag))

theorem marked_shatters {a : ι} {U T : Finset ι} (fresh : a ∉ U) :
    (marked U T a).Shatters U := by
  intro x sub
  let y := if T ⊆ x then insert a x else x
  refine ⟨y,mem_image.mpr ⟨x,mem_powerset.mpr sub,rfl⟩,?_⟩
  dsimp [y]
  split <;> ext i <;> simp only [mem_inter,mem_insert] <;> grind

theorem marked_missing {a : ι} {U T : Finset ι} (fresh : a ∉ U)
    (tu : T ⊆ U) (pos : T.Nonempty) : ¬ HasCube (marked U T a) T := by
  rintro ⟨s,ts,all⟩
  have hs : s ∈ marked U T a := by simpa using all ∅ (empty_subset _)
  have tag : a ∈ s := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    by_cases included : T ⊆ x
    · simp [included]
    · rw [if_neg included] at ts
      exact (included ts).elim
  have reduced := all T Subset.rfl
  have force := marker_forces fresh reduced (mem_sdiff.mpr ⟨tag, fun at_ => fresh (tu at_)⟩)
  obtain ⟨i,hi⟩ := pos
  exact (mem_sdiff.mp (force hi)).2 hi

theorem marked_shatterer {a : ι} {U T : Finset ι} (fresh : a ∉ U)
    (tu : T ⊆ U) (pos : T.Nonempty) :
    (marked U T a).shatterer = U.powerset ∪ ((U \ T).powerset.image (insert a)) := by
  classical
  ext w
  simp only [mem_shatterer,mem_union,mem_powerset,mem_image]
  constructor
  · intro sh
    obtain ⟨s,hs,ws⟩ := sh.exists_superset
    have wu : w ⊆ insert a U := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      apply ws.trans
      have xu := mem_powerset.mp hx
      split
      · exact insert_subset_insert a xu
      · exact xu.trans (subset_insert _ _)
    by_cases aw : a ∈ w
    · right
      refine ⟨w.erase a, ?_, insert_erase aw⟩
      obtain ⟨v,hv,trace⟩ := sh.exists_inter_eq_singleton aw
      have av : a ∈ v := (mem_inter.mp (trace.symm ▸ mem_singleton_self a)).2
      have tv := marker_forces fresh hv av
      intro i hi
      obtain ⟨ne,iw⟩ := mem_erase.mp hi
      apply mem_sdiff.mpr
      refine ⟨(mem_insert.mp (wu iw)).resolve_left ne,?_⟩
      intro it
      have meet := mem_inter.mpr ⟨iw,tv it⟩
      exact ne (mem_singleton.mp (trace ▸ meet))
    · left
      intro i hi
      exact (mem_insert.mp (wu hi)).resolve_left (fun eq => aw (eq ▸ hi))
  · rintro (low|⟨x,xs,rfl⟩)
    · exact (marked_shatters fresh).mono_right low
    intro z sub
    have ax : a ∉ x := fun h => fresh (mem_sdiff.mp (xs h)).1
    by_cases az : a ∈ z
    · let b := (z.erase a) ∪ T
      have tb : T ⊆ b := subset_union_right
      have bu : b ⊆ U := by
        apply union_subset _ tu
        intro i hi
        exact (mem_sdiff.mp (xs ((mem_insert.mp (sub (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)))).1
      refine ⟨insert a b,mem_image.mpr ⟨b, mem_powerset.mpr bu, if_pos tb⟩, ?_⟩
      ext i; simp only [b,mem_inter,mem_insert,mem_union,mem_erase]
      have dx (hx : i ∈ x) := (mem_sdiff.mp (xs hx)).2
      by_cases ia : i = a <;> grind
    · have zx : z ⊆ x := by intro i hi; exact (mem_insert.mp (sub hi)).resolve_left (fun eq => az (eq ▸ hi))
      have zu : z ⊆ U := fun i hi => (mem_sdiff.mp (xs (zx hi))).1
      have no : ¬ T ⊆ z := by
        obtain ⟨i,hi⟩ := pos
        intro h
        exact (mem_sdiff.mp (xs (zx (h hi)))).2 hi
      exact ⟨z,mem_image.mpr ⟨z,mem_powerset.mpr zu,if_neg no⟩,inter_eq_right.mpr sub⟩

/-- The direction-wise power of two is sharp for every pair of nested direction sets. -/
theorem marked_defect {a : ι} {U T : Finset ι} (fresh : a ∉ U)
    (tu : T ⊆ U) (pos : T.Nonempty) :
    (marked U T a).shatterer.card = (marked U T a).card + 2^(U.card - T.card) := by
  rw [marked_shatterer fresh tu pos,card_union_of_disjoint,card_powerset,marked_card fresh,
    card_image_of_injOn,card_powerset,card_sdiff_of_subset tu]
  · intro x hx y hy eq
    have nx : a ∉ x := fun h => fresh (mem_sdiff.mp (mem_powerset.mp hx h)).1
    have ny : a ∉ y := fun h => fresh (mem_sdiff.mp (mem_powerset.mp hy h)).1
    simpa [nx,ny] using congrArg (fun t : Finset ι => t.erase a) eq
  · refine disjoint_left.mpr ?_
    rintro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact fresh (mem_powerset.mp hx (mem_insert_self _ _))

end Green51Shattering

#print axioms Green51Shattering.marked
#print axioms Green51Shattering.marked_card
#print axioms Green51Shattering.marked_shatters
#print axioms Green51Shattering.marked_missing
#print axioms Green51Shattering.marked_shatterer
#print axioms Green51Shattering.marked_defect
