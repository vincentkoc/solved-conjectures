import SplitDominationSets

/-! A clique with a labelled family of pendant vertices. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {K U : Type*} [Fintype K] [Fintype U] [DecidableEq K] [DecidableEq U]

def attachmentRel (f : U → K) : K ⊕ U → K ⊕ U → Prop
  | .inl x,.inl y => x ≠ y
  | .inl x,.inr y => x=f y
  | .inr x,.inl y => f x=y
  | .inr _,.inr _ => False

def attachment (f : U → K) : SimpleGraph (K ⊕ U) where
  Adj := attachmentRel f
  symm := ⟨by rintro (x|x) (y|y) h <;> simp_all [attachmentRel,eq_comm]⟩
  loopless := ⟨by rintro (x|x) <;> simp [attachmentRel]⟩

instance attachmentDecidableAdj (f : U → K) : DecidableRel (attachment f).Adj := by
  rintro (x|x) (y|y) <;> dsimp [attachment,attachmentRel] <;> infer_instance

def core (K U : Type*) [Fintype K] : Finset (K ⊕ U) :=
  (univ : Finset K).disjSum (∅ : Finset U)

theorem attachment_partition (f : U → K) : Partition (attachment f) (core K U) := by
  constructor
  · rintro (x|x) hx (y|y) hy hn <;> simp_all [core,attachment,attachmentRel]
  · rintro (x|x) hx (y|y) hy hn <;> simp_all [core,attachment,attachmentRel]

def fibre (f : U → K) (c : K) := univ.filter (fun u => f u=c)

omit [DecidableEq U] in
theorem attachment_left (f : U → K) (c : K) :
    (attachment f).neighborFinset (.inl c)=(univ.erase c).disjSum (fibre f c) := by
  ext x
  rw [mem_neighborFinset]
  cases x <;> simp [attachment,attachmentRel,fibre,eq_comm]

omit [DecidableEq U] in
theorem attachment_right (f : U → K) (u : U) :
    (attachment f).neighborFinset (.inr u)={.inl (f u)} := by
  ext x
  rw [mem_neighborFinset]
  cases x <;> simp [attachment,attachmentRel,eq_comm]

omit [DecidableEq U] in
theorem degree_core (f : U → K) (c : K) :
    (attachment f).degree (.inl c)=Fintype.card K-1+(fibre f c).card := by
  rw [← card_neighborFinset_eq_degree,attachment_left,card_disjSum,card_erase_of_mem (mem_univ _)]
  rfl

omit [DecidableEq U] in
theorem degree_leaf (f : U → K) (u : U) : (attachment f).degree (.inr u)=1 := by
  rw [← card_neighborFinset_eq_degree,attachment_right,card_singleton]

omit [DecidableEq U] in
theorem attachment_isolate_free [Nonempty K] (f : U → K) (hk : 2 ≤ Fintype.card K) :
    0 < (attachment f).minDegree := by
  obtain ⟨v,hv⟩ := (attachment f).exists_minimal_degree_vertex
  rw [hv]
  cases v with
  | inl c => rw [degree_core]; omega
  | inr u => rw [degree_leaf]; decide

#print axioms Arxiv.«2107.00295».SplitSpectrum.attachment_partition
#print axioms Arxiv.«2107.00295».SplitSpectrum.degree_core

end Arxiv.«2107.00295».SplitSpectrum
