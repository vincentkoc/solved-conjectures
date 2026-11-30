import Green51TranslatedCircuitBudget
import Green51PairCoverRealization
import Green51StarBoundaryWords

/-! # Residual circuit labels after the selected rows have been averaged -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51BoundaryRank

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I]

theorem coded_zero_outside (Z H B : Finset E) (sub : B⊆Z) (zero : coded (Z\H) B=0) :
    B\H=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hit := (mem_sdiff.mp hx).1
  let j : (↑(Z\H) : Type _) := ⟨x,mem_sdiff.mpr ⟨sub hit,(mem_sdiff.mp hx).2⟩⟩
  have eq := congrFun zero ((numbered (Z\H)).symm j)
  simp [coded,j,hit] at eq

theorem restricted_off_card (C R B : Finset V) :
    (restricted (C\R) B).card≤(B\R).card := by
  have id := congrArg Finset.card (restricted_map (C\R) B)
  simp only [card_map] at id
  rw [id]
  apply card_le_card
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩

theorem residual_controls (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (X : Finset I) (sub : ∀ i,A i⊆Z) (contract : ∀ P,(bits S P).card≤ P.card+(bits A P).card)
    (Q : (↑(C\X.biUnion S) : Type _) → (↑(C\X.biUnion S) : Type _) → Word (Z\X.biUnion A).card)
    (edge : ∀ i j,i≠j → ∃ u,restricted (C\X.biUnion S) (S u)={i,j} ∧ coded (Z\X.biUnion A) (A u)=Q i j) :
    Allows Q univ ⊥ ((X.card+(X.biUnion A).card-(X.biUnion S).card)/2) := by
  classical
  intro Y _ z hz k word
  have z0 : z=0 := by simpa using hz
  obtain ⟨P,pay,read,code⟩ := present _ _ S A Q edge word
  have inc : bits A P⊆Z := (bits_subset A P).trans (biUnion_subset.mpr (fun i _ => sub i))
  have vanished := coded_zero_outside Z (X.biUnion A) (bits A P) inc (code.trans z0)
  have budget := translated_budget S A X P contract
  rw [vanished,card_empty] at budget
  have bound := restricted_off_card C (X.biUnion S) (bits S P)
  rw [read] at bound
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.coded_zero_outside
#print axioms Green51BoundaryRank.restricted_off_card
#print axioms Green51BoundaryRank.residual_controls
