import Erdos722FullFillingOrbits

/-! # Exact class multiplicity for asymmetric star-free fillings -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem nonsymmetric_iff {d : ℕ} (hd : 3≤d) (a : AllFillings d) :
    a∉symmetricFillings d hd ↔ Nat.card (automorphisms (design d hd a))=1 := by
  refine ⟨good_group hd,?_⟩
  intro card h
  let E := automorphisms (system d hd a).blocks
  have eq : Nat.card E=1 := (Nat.card_congr (automorphismRelabel (fourLabels d) _).toEquiv).trans card
  have small : Subsingleton E := (Nat.card_eq_one_iff_unique.mp eq).1
  obtain ⟨e,ne,iso⟩ := (mem_filter.mp h).2
  exact ne (congrArg Subtype.val (small.elim (⟨e,iso⟩ : E) 1))

theorem unmarked_saturated {d : ℕ} (hd : 3≤d) {a b : AllFillings d}
    (ha : a∈unmarkedGood d hd) (same : fillingClass d hd a=fillingClass d hd b) :
    b∈unmarkedGood d hd := by
  obtain ⟨trivial,free⟩ := unmarked_properties ha
  have card : Nat.card (automorphisms (design d hd a))=Nat.card (automorphisms (design d hd b)) := by
    obtain ⟨e,he⟩ := class_eq_iff.mp same
    rw [← he]
    exact Nat.card_congr (automorphismRelabel e _).toEquiv
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro off
  rcases mem_union.mp off with sym|star
  · exact ((nonsymmetric_iff hd b).mpr (card.symm.trans trivial)) sym
  · obtain ⟨o,ho⟩ := (mem_filter.mp star).2
    exact excludes_star hd a free (system d hd b) (full_compatible d (pathArray d hd) b) o ho same.symm

def unmarkedClasses (d : ℕ) (hd : 3≤d) := (unmarkedGood d hd).image (fillingClass d hd)

private theorem class_size {d : ℕ} (hd : 3≤d) (C) (hC : C∈unmarkedClasses d hd) :
    ((unmarkedGood d hd).filter fun b => fillingClass d hd b=C).card=4^(2^d) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hC
  let G := (unmarkedGood d hd).filter fun b => fillingClass d hd b=fillingClass d hd a
  have same (t : Cube d → Fibre) : fillingClass d hd a=fillingClass d hd (translateFill a t) :=
    (filling_class_iff hd ..).mpr ⟨t,rfl⟩
  let f (t : Cube d → Fibre) : G := ⟨_,mem_filter.mpr ⟨unmarked_saturated hd ha (same t),(same t).symm⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro t u eq
      exact shifts_free hd ((nonsymmetric_iff hd a).mpr (unmarked_properties ha).1) (congrArg Subtype.val eq)
    · rintro ⟨b,hb⟩
      obtain ⟨t,eq⟩ := (filling_class_iff hd a b).mp (mem_filter.mp hb).2.symm
      exact ⟨t,Subtype.ext eq⟩
  calc
    G.card=Nat.card G := (Nat.card_eq_finsetCard G).symm
    _=Nat.card (Cube d → Fibre) := (Nat.card_congr (Equiv.ofBijective f bij)).symm
    _=4^(2^d) := by simp [Nat.card_eq_fintype_card,Cube,Fibre]

/-- Each unlabelled class in this family has exactly four to the number of
base points many distinct representatives in the labelled filling space. -/
theorem unmarked_class_mass (d : ℕ) (hd : 3≤d) :
    (unmarkedClasses d hd).card*4^(2^d)=(unmarkedGood d hd).card := by
  have h := card_eq_sum_card_image (fillingClass d hd) (unmarkedGood d hd)
  change _=∑ C∈unmarkedClasses d hd,((unmarkedGood d hd).filter fun b => fillingClass d hd b=C).card at h
  rw [h]
  simp only [sum_congr rfl (class_size hd),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem unmarked_class_bound (d : ℕ) (hd : 3≤d) :
    let n := 2^d
    let W := 3^(blockLoss d)
    let V := 64^(pencilSize d)
    (W*V-(4^n-1)*V-n*W)*55296^(blockNumber n) ≤ W*V*((unmarkedClasses d hd).card*4^n) := by
  simpa only [unmarked_class_mass] using unmarked_count d hd

theorem unmarked_classes_disjoint {d : ℕ} {hd : 6≤d} (L : Layout d hd) :
    Disjoint (unmarkedClasses (d+2) (by omega)) (starClasses L ∪ latinClasses d hd) := by
  apply Finset.disjoint_left.mpr
  intro C hc old
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨hs,hl⟩ := excludes_earlier L a (unmarked_properties ha).2
  exact (mem_union.mp old).elim hs hl

#print axioms unmarked_saturated
#print axioms unmarkedClasses
#print axioms unmarked_class_mass
#print axioms unmarked_class_bound
#print axioms unmarked_classes_disjoint
end
end Erdos722.PathTransport
