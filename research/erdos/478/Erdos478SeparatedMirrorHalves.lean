import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Evenly many separated collision intervals, closed under reflection, divide equally between two halves. -/
namespace Erdos478.RobustHalves
open Finset

theorem mirror_half_counts (S : Finset ℕ) (h k q : ℕ) (count : S.card=2*q)
    (small : ∀ i ∈ S,i + k ≤ 2 * h) (mirror : ∀ i ∈ S,2 * h-(i + k) ∈ S)
    (separated : ∀ i ∈ S,∀ j ∈ S,i < j → i + k < j) :
    (S.filter (fun i => i + k < h)).card = q ∧ (S.filter (fun i => h < i)).card = q ∧
    ∀ i ∈ S, i + k < h ∨ h < i := by
  let L := S.filter fun i => i + k < h
  let R := S.filter fun i => h < i
  let C := S.filter fun i => i ≤ h ∧ h ≤ i + k
  let f := fun i => 2 * h-(i + k)
  have inv (i) (mem : i ∈ S) : f (f i)=i := by
    have := small i mem
    dsimp [f]
    omega
  have equal : L.card=R.card := by
    apply card_nbij' f f
    · intro i hi
      obtain ⟨mem,low⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mirror i mem,by dsimp [f]; omega⟩
    · intro i hi
      obtain ⟨mem,high⟩ := mem_filter.mp hi
      have := small i mem
      exact mem_filter.mpr ⟨mirror i mem,by dsimp [f]; omega⟩
    · intro i hi
      exact inv i (mem_filter.mp hi).1
    · intro i hi
      exact inv i (mem_filter.mp hi).1
  have central : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨si,ai,bi⟩ := mem_filter.mp hi
    obtain ⟨sj,aj,bj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with lt|eq|gt
    · have := separated i si j sj lt
      omega
    · exact eq
    · have := separated j sj i si gt
      omega
  have dis : Disjoint L R := disjoint_left.mpr fun i a b => by
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  have outside : Disjoint (L∪R) C := by
    apply disjoint_left.mpr
    intro i hi hc
    obtain ⟨_,low,high⟩ := mem_filter.mp hc
    rcases mem_union.mp hi with a|b
    · have := (mem_filter.mp a).2; omega
    · have := (mem_filter.mp b).2; omega
  have split : (L∪R)∪C=S := by
    ext i
    by_cases mem : i ∈ S
    · simp only [L,R,C,mem_union,mem_filter,mem,true_and,iff_true]
      omega
    · simp [L,R,C,mem]
  have sizes := congrArg card split
  rw [card_union_of_disjoint outside,card_union_of_disjoint dis] at sizes
  have empty : C=∅ := card_eq_zero.mp (by omega)
  refine ⟨by change L.card = q;omega,by change R.card = q;omega,?_⟩
  intro i mem
  by_contra! hc
  have bad : i ∈ C := mem_filter.mpr ⟨mem,by omega,by omega⟩
  simp [empty] at bad

#print axioms mirror_half_counts
end Erdos478.RobustHalves
