import Erdos722SublineUniquenessDegree
import Erdos722InducedPunctureIncidence
import Erdos722PrimeExponentPunctures
import Erdos722RefinementBlockCounts

/-! The induced subpartitions of every admissible order form an exact
Steiner triple-incidence design on the entire ambient point set. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K F : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
noncomputable section

/-- Subsets of the specified size inducing complete puncture systems at
every point of the subset. -/
def subpartitions (K : Type*) [Field K] [DecidableEq K] [Fintype K] (n : ℕ) :
    Finset (Finset (OnePoint K)) := by
  classical
  exact univ.filter fun U ↦ U.card=n ∧ ∀ t∈U,(induced U t).IsBlockDesign 3 4

theorem mem_subpartitions (n : ℕ) (hn : 3≤n) (U : Finset (OnePoint K)) :
    U∈subpartitions K n ↔ isSubfieldLine U ∧ U.card=n := by
  classical
  simp only [subpartitions,mem_filter,mem_univ,true_and,induced_iff_closed]
  constructor
  · rintro ⟨size,all⟩
    have card : 3≤U.card := size ▸ hn
    obtain ⟨t,ht,s,hs,ne⟩ := one_lt_card.mp (by omega : 1<U.card)
    exact ⟨(two_hole_criterion card ht hs ne).mp ⟨all _ ht,all _ hs⟩,size⟩
  · exact fun ⟨line,size⟩ ↦ ⟨size,fun _ ht ↦ subfieldLine_closed line ht⟩

theorem complete_collection [Field F] [Fintype F] (f : F →+* K) :
    subpartitions K (Nat.card F+1)=Sublines.blocks f (Equiv.refl _) := by
  have h : 1<Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  ext U
  exact (mem_subpartitions _ (by omega) U).trans (supports_of_order f U).symm

theorem collection_design {e d : ℕ} (he : 0<e) (ed : e∣d) (order : Nat.card K=2^d) :
    (subpartitions K (2^e+1)).IsBlockDesign 3 (2^e+1) := by
  classical
  let F := GaloisField 2 e
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨f⟩ := embeds_at_divisor he ed order
  have h : Nat.card F=2^e := GaloisField.card 2 e he.ne'
  rw [←h,complete_collection f,Nat.card_eq_fintype_card]
  exact Sublines.blocks_isBlockDesign f (Equiv.refl _)

theorem subpartition_count {e d : ℕ} (he : 0<e) (ed : e∣d) (order : Nat.card K=2^d) :
    (subpartitions K (2^e+1)).card*(2^e+1).choose 3=(2^d+1).choose 3 := by
  classical
  have h := BlockRefinements.design_size (collection_design he ed order)
  rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,
    ←Nat.card_eq_fintype_card,order] at h
  exact h

#print axioms mem_subpartitions
#print axioms complete_collection
#print axioms collection_design
#print axioms subpartition_count
end
end Erdos722.TwoPunctures
