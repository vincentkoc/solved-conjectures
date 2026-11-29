import Erdos722RefinementBlockCounts
import Erdos722TrimmedMatchingPartition

/-! # The exact replication number used to partition a triple design into small matchings -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem point_replication {t k : ℕ} {D : Finset (Finset X)}
    (design : D.IsBlockDesign (t+1) (k+1)) (x : X) :
    (D.filter (fun B => x∈B)).card*k.choose t=(Fintype.card X-1).choose t := by
  let S := D.filter (fun B => x∈B)
  let options (B : Finset X) := (B.erase x).powersetCard t
  let U := (univ : Finset X).erase x
  have eq : S.biUnion options=U.powersetCard t := by
    ext A
    constructor
    · intro h
      obtain ⟨B,_,ha⟩ := mem_biUnion.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp ha
      exact mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp (sub hy)).1,mem_univ _⟩,size⟩
    · intro h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp h
      have nx : x∉A := fun hx => (mem_erase.mp (sub hx)).1 rfl
      have card : (insert x A).card=t+1 := by rw [card_insert_of_notMem nx,size]
      obtain ⟨B,⟨hb,cover⟩,_⟩ := design.2 (insert x A) card
      refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,cover (mem_insert_self ..)⟩,mem_powersetCard.mpr ⟨?_,size⟩⟩
      intro y hy
      exact mem_erase.mpr ⟨(mem_erase.mp (sub hy)).1,cover (mem_insert_of_mem hy)⟩
  have dis : (S:Set (Finset X)).PairwiseDisjoint options := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro A hA hA'
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hA
    have other := (mem_powersetCard.mp hA').1
    have nx : x∉A := fun hx => (mem_erase.mp (sub hx)).1 rfl
    have card : (insert x A).card=t+1 := by rw [card_insert_of_notMem nx,size]
    exact ne (unique_carrier design card.ge (mem_filter.mp hB).1 (mem_filter.mp hC).1
      (insert_subset (mem_filter.mp hB).2 (sub.trans (erase_subset ..)))
      (insert_subset (mem_filter.mp hC).2 (other.trans (erase_subset ..))))
  have count := congrArg card eq
  rw [card_biUnion dis,card_powersetCard] at count
  have each (B : Finset X) (hb : B∈S) : (options B).card=k.choose t := by
    obtain ⟨hB,hx⟩ := mem_filter.mp hb
    simp only [options,card_powersetCard,card_erase_of_mem hx,design.1 B hB,Nat.add_sub_cancel]
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  simpa only [U,card_erase_of_mem (mem_univ x),card_univ] using count

#print axioms point_replication
end
end Erdos722.BlockRefinements
