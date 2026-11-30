import Green51FreeSyndromeCoordinates

/-! # Extending an arbitrary Boolean pattern to a cancelled mask -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51CircuitTrades Green51SixBlocks
open scoped Classical symmDiff
namespace Green51CircuitSwitches

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E]

theorem extend_pattern (Y B : Finset I) (by' : B ⊆ Y) (S : I → Finset V) (A : I → Finset E)
    (single : ∀ i ∈ Y \ B, ∃ W ⊆ insert i B,i ∈ W ∧ bits S W = ∅ ∧ bits A W = ∅)
    (P : Finset I) (pout : P ⊆ Y \ B) :
    ∃ Q ∈ cancelled Y S A,Q \ B = P := by
  classical
  induction P using Finset.induction with
  | empty =>
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [bits]⟩,by simp⟩
  | insert i P hi ih =>
    obtain ⟨Q,q,qp⟩ := ih ((subset_insert _ _).trans pout)
    obtain ⟨qt,sq,aq⟩ := mem_filter.mp q
    have iout := pout (mem_insert_self i P)
    obtain ⟨W,wb,iw,sw,aw⟩ := single i iout
    have wy := wb.trans (insert_subset (mem_sdiff.mp iout).1 by')
    refine ⟨Q ∆ W,mem_filter.mpr ⟨mem_powerset.mpr
      (symmDiff_subset_union.trans (union_subset (mem_powerset.mp qt) wy)),by simp [bits_delta,sq,aq,sw,aw]⟩,?_⟩
    ext x
    by_cases xb : x ∈ B
    · have xin : x ∉ insert i P := fun hit => (mem_sdiff.mp (pout hit)).2 xb
      simp [xb,xin]
    have eq : x ∈ Q ↔ x ∈ P := by rw [←qp];simp [xb]
    have mark : x ∈ W ↔ x = i :=
      ⟨fun hit => (mem_insert.mp (wb hit)).resolve_right xb,fun e => e ▸ iw⟩
    by_cases xi : x = i
    · subst x
      simp [mem_symmDiff,xb,iw,eq,hi]
    · simp [mem_symmDiff,xb,mark,xi,eq]

theorem systematic_masks (Y : Finset I) (K : Finset V) (L : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sub : ∀ i ∈ Y,S i ⊆ K) (incl : ∀ i ∈ Y,A i ⊆ L) :
    ∃ B ⊆ Y,B.card ≤ K.card + L.card ∧
      ∀ P ⊆ Y \ B, ∃ Q ∈ cancelled Y S A,Q \ B = P := by
  obtain ⟨B,by',sz,single⟩ := syndrome_basis Y K L S A sub incl
  exact ⟨B,by',sz,extend_pattern Y B by' S A single⟩

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.extend_pattern
#print axioms Green51CircuitSwitches.systematic_masks
