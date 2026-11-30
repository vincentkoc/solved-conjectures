import Green51OccupancyTypes

/-! # Words with a given histogram of letter multiplicities -/

open scoped Pointwise

open Finset Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical
variable (I X : Type*) [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
variable {d : ℕ}

noncomputable def good_words (m : Fin (d+1) → ℕ) :=
  (words X m).biUnion (fun w : X → Fin (d+1) => words I (fun x => (w x).val))

theorem word_witness {m : Fin (d+1) → ℕ} {v : I → X} :
    v∈good_words I X m ↔ ∃ w : X → Fin (d+1),Green51OccupancyTypes.multiplicity w=m ∧ ∀ x,Green51OccupancyTypes.multiplicity v x=(w x).val := by
  simp [good_words,words,funext_iff]

theorem word_size_product {M : Type*} [CommMonoid M] {m : Fin (d+1) → ℕ} (w : X → Fin (d+1))
    (hw : Green51OccupancyTypes.multiplicity w=m) (f : Fin (d+1) → M) :
    (∏ x:X,f (w x))=∏ j,f j^m j := by
  simpa only [prod_const,←hw,Green51OccupancyTypes.multiplicity] using (Finset.prod_fiberwise' (univ : Finset X) w f).symm

theorem word_size_sum {m : Fin (d+1) → ℕ} (w : X → Fin (d+1)) (hw : Green51OccupancyTypes.multiplicity w=m) :
    (∑ x:X,(w x).val)=∑ j,m j*j.val := by
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,←hw,Green51OccupancyTypes.multiplicity] using (Finset.sum_fiberwise' (univ : Finset X) w Fin.val).symm

theorem words_disjoint {w z : X → Fin (d+1)} (neq : w≠z) :
    Disjoint (words I (fun x => (w x).val)) (words I (fun x => (z x).val)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hz
  have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hz).2
  exact neq (funext (fun x => Fin.ext (congrFun eq x)))

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.good_words
#print axioms Green51TypedCoordinateMenus.word_witness
#print axioms Green51TypedCoordinateMenus.word_size_product
#print axioms Green51TypedCoordinateMenus.word_size_sum
#print axioms Green51TypedCoordinateMenus.words_disjoint
