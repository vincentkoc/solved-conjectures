import Mathlib

/-! # the number of odd supports of size at least three -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51EvenRelationCovers

variable {I : Type*} [Fintype I]

noncomputable def oddSupports (I : Type*) [Fintype I] : Finset (Finset I) :=
  univ.filter fun S => Odd S.card

noncomputable def candidates (I : Type*) [Fintype I] : Finset (Finset I) :=
  (oddSupports I).filter fun S => 2 ≤ S.card

theorem odd_supports_card (i : I) : (oddSupports I).card = 2^(Fintype.card I-1) := by
  classical
  let P := ((univ : Finset I).erase i).powerset
  let extend := fun S : Finset I => if Odd S.card then S else insert i S
  have fresh (S : Finset I) (h : S ∈ P) : i ∉ S := by
    intro hi
    exact notMem_erase i univ ((mem_powerset.mp h) hi)
  have erase_extend (S : Finset I) (h : S ∈ P) : (extend S).erase i = S := by
    dsimp [extend]
    split
    · exact erase_eq_of_notMem (fresh S h)
    · exact erase_insert (fresh S h)
  have card_eq : P.card = (oddSupports I).card := by
    apply card_bij (fun S _ => extend S)
    · intro S h
      simp only [oddSupports,mem_filter,mem_univ,true_and]
      by_cases par : Odd S.card
      · simpa [extend,par] using par
      · rw [show extend S = insert i S from if_neg par,card_insert_of_notMem (fresh S h)]
        exact Nat.odd_add_one.mpr par
    · intro S hs T ht eq
      simpa only [erase_extend S hs,erase_extend T ht] using congrArg (fun U : Finset I => U.erase i) eq
    · intro U hu
      have odd : Odd U.card := (mem_filter.mp hu).2
      have he : U.erase i ∈ P := mem_powerset.mpr (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ x⟩)
      refine ⟨U.erase i,he,?_⟩
      by_cases hit : i ∈ U
      · have reduced : ¬ Odd (U.erase i).card := by
          rw [card_erase_of_mem hit]
          obtain ⟨d,hd⟩ := odd
          rintro ⟨a,ha⟩
          omega
        rw [show extend (U.erase i) = insert i (U.erase i) from if_neg reduced,insert_erase hit]
      · rw [erase_eq_of_notMem hit]
        exact if_pos odd
  rw [←card_eq,card_powerset,card_erase_of_mem (mem_univ i),card_univ]

theorem candidates_card (i : I) : (candidates I).card = 2^(Fintype.card I-1)-Fintype.card I := by
  classical
  let singles := (univ : Finset I).image (fun j => ({j} : Finset I))
  have single_card : singles.card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ (fun a b eq => singleton_injective eq),card_univ]
  have other : (oddSupports I).filter (fun S => ¬2 ≤ S.card) = singles := by
    ext S
    simp only [oddSupports,singles,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨a,h⟩,small⟩
      have one : S.card = 1 := by omega
      obtain ⟨j,eq⟩ := card_eq_one.mp one
      exact ⟨j,eq.symm⟩
    · rintro ⟨j,rfl⟩
      simp
  have split := card_filter_add_card_filter_not (s := oddSupports I) (fun S => 2 ≤ S.card)
  rw [other,single_card,odd_supports_card i] at split
  change ((oddSupports I).filter _).card = _
  omega

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.odd_supports_card
#print axioms Green51EvenRelationCovers.candidates_card
