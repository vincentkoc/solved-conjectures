import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel

/-! # Lost representations after deleting sites from a translate template -/

open Finset
open scoped Pointwise

namespace Green39DeletedSiteMarks

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- All possible centres that cover `z` using a site of the original template. -/
def centres (z : G) (S : Finset G) : Finset G := S.image (z - ·)

theorem mem_centres {z a : G} {S : Finset G} : a ∈ centres z S ↔ z - a ∈ S := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    simpa only [sub_sub_cancel] using ht
  · intro h
    exact mem_image.mpr ⟨z-a, h, sub_sub_cancel z a⟩

theorem covered {z : G} {A S : Finset G} :
    z ∈ A + S ↔ ∃ a ∈ A, z - a ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_add.mp h
    exact ⟨a, ha, by simpa using ht⟩
  · rintro ⟨a, ha, h⟩
    exact mem_add.mpr ⟨a, ha, z-a, h, by abel⟩

/-- A prescribed centre is the unique possible contributor to its deleted-site output. -/
def isolated (A S : Finset G) (a t : G) : Prop :=
  a ∈ A ∧ Disjoint A ((centres (a+t) S).erase a)

theorem erase_fails {A S : Finset G} {z t : G} :
    z ∉ A + S.erase t ↔ z ∉ A + S ∨ isolated A S (z-t) t := by
  simp only [covered, mem_erase, not_exists, not_and]
  unfold isolated
  rw [sub_add_cancel]
  constructor
  · intro missing
    by_cases h : z-t ∈ A
    · right
      refine ⟨h, disjoint_left.mpr ?_⟩
      intro a ha inwin
      obtain ⟨ne, poss⟩ := mem_erase.mp inwin
      apply missing a ha _ (mem_centres.mp poss)
      intro e
      exact ne (by rw [← e, sub_sub_cancel])
    · left
      intro a ha hs
      apply missing a ha _ hs
      rintro eq
      exact h (by rwa [← eq, sub_sub_cancel])
  · rintro (none | ⟨_, alone⟩) a ha ne hs
    · exact none a ha hs
    · apply disjoint_left.mp alone ha
      refine mem_erase.mpr ⟨?_, mem_centres.mpr hs⟩
      rintro rfl
      exact ne (sub_sub_cancel _ _)

/-- A vacancy in a damaged template with two or more contributors in the original
template forces two distinct deleted sites to have occupied centres. -/
theorem lost_cases {A S H : Finset G} {z : G}
    (original : z ∈ A + S) (missing : z ∉ A + (S \ H)) :
    (∃ t ∈ H, isolated A S (z-t) t) ∨
      ∃ t ∈ H, ∃ u ∈ H, t ≠ u ∧ z-t ∈ A ∧ z-u ∈ A := by
  obtain ⟨a, ha, hs⟩ := covered.mp original
  have deleted (b : G) (hb : b ∈ A) (h : z-b ∈ S) : z-b ∈ H := by
    by_contra no
    exact missing (covered.mpr ⟨b, hb, mem_sdiff.mpr ⟨h, no⟩⟩)
  by_cases sole : Disjoint A ((centres z S).erase a)
  · left
    refine ⟨z-a, deleted a ha hs, ?_⟩
    simpa only [isolated, sub_sub_cancel, add_sub_cancel] using And.intro ha sole
  · right
    obtain ⟨b, hb, other⟩ := not_disjoint_iff.mp sole
    obtain ⟨ba, poss⟩ := mem_erase.mp other
    refine ⟨z-a, deleted a ha hs, z-b, deleted b hb (mem_centres.mp poss), ?_, ?_, ?_⟩
    · exact fun eq => ba (sub_right_injective eq.symm)
    · simpa only [sub_sub_cancel] using ha
    · simpa only [sub_sub_cancel] using hb

#print axioms mem_centres
#print axioms covered
#print axioms erase_fails
#print axioms lost_cases

end Green39DeletedSiteMarks
