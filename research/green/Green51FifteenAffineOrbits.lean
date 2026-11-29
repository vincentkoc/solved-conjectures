import Green51FifteenPointPresentation
import Green51FifteenExtensionModels

/-! # Four affine orbits and a positive extension count at every fifteen-point avoider -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenPhysical Green51SixteenSites
open Green51SixteenOrbits Green51FifteenModels
open scoped Classical
namespace Green51FifteenOrbits
local notation "F" => ZMod 2
local notation "V" => Cube 11

private def octads (A : Finset V) := (subsets A 8).card
private def allowed : Finset ℕ := {15,7,6,5}

private theorem range_octads {A : Finset V} (size : A.card=15) (safe : ¬∃p,FlatAt A p) :
    octads A∈allowed := by
  obtain ⟨_,_,h⟩ := Green51FifteenPhysical.presentation size safe
  rcases h with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> simp [octads,allowed,a]

private theorem degrees_match {A B : Finset V} (ab : AffineCopy A B) :
    (extensions A).card=(extensions B).card := by
  obtain ⟨g,t,rfl⟩ := ab;exact extension_count_image A g t

theorem representative {A : Finset V} (size : A.card=15) (safe : ¬∃p,FlatAt A p) :
    ∃!i : Fin 4,AffineCopy (model i) A := by
  let v (i : Fin 4) := octads (model i)
  have inj : Function.Injective v := by
    intro i j h
    have rel := (Green51FifteenPhysical.equivalent_iff (valid i).1 (valid j).1 (valid i).2 (valid j).2).mpr h
    exact distinct ((extensions_count i).symm.trans ((degrees_match rel).trans (extensions_count j)))
  have all : univ.image v=allowed := by
    apply eq_of_subset_of_card_le
    · intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact range_octads (valid i).1 (valid i).2
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin];decide
  obtain ⟨i,_,eq⟩ := mem_image.mp (all.symm ▸ range_octads size safe)
  refine ⟨i,(Green51FifteenPhysical.equivalent_iff (valid i).1 size (valid i).2 safe).mpr eq,?_⟩
  intro j hj
  exact inj (((Green51FifteenPhysical.equivalent_iff (valid j).1 size (valid j).2 safe).mp hj).trans eq.symm)

theorem classification {A : Finset V} (size : A.card=15) (safe : ¬∃p,FlatAt A p) :
    ∃i : Fin 4,AffineCopy (model i) A ∧ (extensions A).card=degree i := by
  obtain ⟨i,h,_⟩ := representative size safe
  exact ⟨i,h,(degrees_match h).symm.trans (extensions_count i)⟩

theorem degree_iff {A B : Finset V} (a : A.card=15) (b : B.card=15)
    (sa : ¬∃p,FlatAt A p) (sb : ¬∃p,FlatAt B p) :
    AffineCopy A B ↔ (extensions A).card=(extensions B).card := by
  constructor
  · exact degrees_match
  · intro eq
    obtain ⟨i,hi,ai⟩ := classification a sa
    obtain ⟨j,hj,bj⟩ := classification b sb
    obtain rfl : i=j := distinct (ai.symm.trans (eq.trans bj))
    have h₁ := (Green51FifteenPhysical.equivalent_iff (valid i).1 a (valid i).2 sa).mp hi
    have h₂ := (Green51FifteenPhysical.equivalent_iff (valid i).1 b (valid i).2 sb).mp hj
    exact (Green51FifteenPhysical.equivalent_iff a b sa sb).mpr (h₁.symm.trans h₂)

theorem at_least_seventy_two {A : Finset V} (size : A.card=15) (safe : ¬∃p,FlatAt A p) :
    72≤(extensions A).card := by
  obtain ⟨i,_,eq⟩ := classification size safe
  rw [eq];fin_cases i <;> decide

end Green51FifteenOrbits
#print axioms Green51FifteenOrbits.representative
#print axioms Green51FifteenOrbits.classification
#print axioms Green51FifteenOrbits.degree_iff
#print axioms Green51FifteenOrbits.at_least_seventy_two
