import Green51TwoBitExpansion

/-! # Counting simultaneous cancellations of two row syndromes -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51SixBlocks
open scoped Classical symmDiff
namespace Green51CircuitTrades

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E]

def cancelled (T : Finset I) (S : I → Finset V) (A : I → Finset E) :=
  T.powerset.filter (fun P => bits S P=∅ ∧ bits A P=∅)

theorem zero_masks (T : Finset I) (K : Finset V) (L : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sub : ∀ i∈T,S i⊆K) (incl : ∀ i∈T,A i⊆L) :
    2^(T.card-(K.card+L.card))≤(cancelled T S A).card := by
  classical
  let f (P : Finset I) := (bits S P,bits A P)
  let codes := K.powerset ×ˢ L.powerset
  by_cases few : T.card≤K.card+L.card
  · have emp : ∅∈cancelled T S A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [bits]⟩
    rw [Nat.sub_eq_zero_of_le few,pow_zero]
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨∅,emp⟩)
  have maps (P : Finset I) (hp : P∈T.powerset) : f P∈codes := by
    have pt := mem_powerset.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr ((bits_subset S P).trans (biUnion_subset.mpr fun i hi => sub i (pt hi))),
      mem_powerset.mpr ((bits_subset A P).trans (biUnion_subset.mpr fun i hi => incl i (pt hi)))⟩
  have ne : codes.Nonempty := ⟨(∅,∅),by simp [codes]⟩
  have volume : codes.card*2^(T.card-(K.card+L.card))≤T.powerset.card := by
    simp only [codes,card_product,card_powerset,←pow_add]
    exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by omega))
  obtain ⟨c,_,cap⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps ne volume
  let B := T.powerset.filter (fun P => f P=c)
  change 2^(T.card-(K.card+L.card))≤B.card at cap
  obtain ⟨P,hp⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) cap)
  have a := mem_filter.mp hp
  have inside : B.image (· ∆ P)⊆cancelled T S A := by
    rintro X hx
    obtain ⟨U,ub,rfl⟩ := mem_image.mp hx
    obtain ⟨ut,same⟩ := mem_filter.mp ub
    have eq := same.trans a.2.symm
    have v := congrArg Prod.fst eq
    have z := congrArg Prod.snd eq
    change bits S U=bits S P at v
    change bits A U=bits A P at z
    refine mem_filter.mpr ⟨mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp ut) (mem_powerset.mp a.1))),?_⟩
    simp [bits_delta,v,z]
  have size := card_le_card inside
  rw [card_image_of_injective _ (symmDiff_left_injective P)] at size
  exact cap.trans size

end Green51CircuitTrades

#print axioms Green51CircuitTrades.zero_masks
