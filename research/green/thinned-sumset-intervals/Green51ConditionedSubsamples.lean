import Green51RestrictedSamplingFibers

/-! # Bounding the probability that a well-populated cell has no good subsample -/

open scoped Pointwise

open Finset Green51HereditaryEditRadius
namespace Green51ThinnedSumsetInterval
open scoped Classical

noncomputable def cell_failures {V : Type*} [DecidableEq V] (P X : Finset V) (s t : ℕ) (D : Finset (Finset V)) :=
  (P.powersetCard s).filter fun A => t≤(A∩X).card ∧ (A∩X).powersetCard t ⊆ D

theorem restricted_fiber_bound {V : Type*} [DecidableEq V] {P X : Finset V} (xp : X⊆P) (s t a : ℕ) (sa : a≤ s)
    (D : Finset (Finset V)) (dx : D⊆X.powersetCard t) :
    ((cell_failures P X s t D).filter (fun A => (A∩X).card=a)).card*X.card.choose t ≤
      (occupation_slice P X s a).card*D.card := by
  classical
  by_cases ta : t≤a
  · let R := forced_inside X a t D
    have eq : (cell_failures P X s t D).filter (fun A => (A∩X).card=a)=restriction_family P X s R := by
      ext A
      simp only [cell_failures,restriction_family,R,forced_inside,mem_filter,mem_powersetCard,inter_subset_right,true_and]
      constructor
      · rintro ⟨⟨h,_,good⟩,sz⟩;exact ⟨h,⟨sz,good⟩⟩
      · rintro ⟨h,sz,good⟩;exact ⟨⟨h,sz ▸ ta,good⟩,sz⟩
    rw [eq,restriction_count xp sa R (filter_subset ..),occupation_count xp sa]
    have up := nested_count_on X a t ta D dx
    change R.card*X.card.choose t≤D.card*X.card.choose a at up
    calc
      _ = (R.card*X.card.choose t)*(P\X).card.choose (s-a) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ up
      _ = _ := by ring
  · have empty : ((cell_failures P X s t D).filter (fun A => (A∩X).card=a))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A h
      obtain ⟨m,sz⟩ := mem_filter.mp h
      exact ta (sz ▸ (mem_filter.mp m).2.1)
    simp [empty]

theorem cell_failure_count {V : Type*} [DecidableEq V] {P X : Finset V} (xp : X⊆P) (s t : ℕ)
    (D : Finset (Finset V)) (dx : D⊆X.powersetCard t) :
    (cell_failures P X s t D).card*X.card.choose t ≤ P.card.choose s*D.card := by
  classical
  let score (A : Finset V) := (A∩X).card
  let W := cell_failures P X s t D
  have small (A : Finset V) (h : A∈P.powersetCard s) : score A∈range (s+1) := by
    have inc := card_le_card (inter_subset_left : A∩X⊆A)
    have sz := (mem_powersetCard.mp h).2
    exact mem_range.mpr (by dsimp [score];omega)
  have l := card_eq_sum_card_fiberwise (s:=W) (t:=range (s+1)) (f:=score) (fun A h => small A (mem_filter.mp h).1)
  have r := card_eq_sum_card_fiberwise (s:=P.powersetCard s) (t:=range (s+1)) (f:=score) small
  have sum := sum_le_sum (s:=range (s+1)) (fun a ha => restricted_fiber_bound xp s t a (by have e:=mem_range.mp ha;omega) D dx)
  rw [←sum_mul,←sum_mul] at sum
  change (∑ a∈range (s+1),(W.filter (fun A => score A=a)).card)*X.card.choose t ≤
    (∑ a∈range (s+1),((P.powersetCard s).filter (fun A => score A=a)).card)*D.card at sum
  rw [←l,←r,card_powersetCard] at sum
  exact sum

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.cell_failures
#print axioms Green51ThinnedSumsetInterval.restricted_fiber_bound
#print axioms Green51ThinnedSumsetInterval.cell_failure_count
