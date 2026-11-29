import Green51AvoidingSetGrowth

/-! # One- and two-point frequencies in slices with forbidden directions -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem avoid_subset {A T B C : Finset V} {j k : ℕ} (good : C∈avoiding A T j)
    (sub : B⊆C) (size : B.card=k) : B∈avoiding A T k := by
  obtain ⟨old,h⟩ := mem_filter.mp good
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (mem_powersetCard.mp old).1,size⟩,
    h.mono_left (add_subset_add sub sub)⟩

theorem erase_avoids {A T C : Finset V} {j : ℕ} (good : C∈avoiding A T j) {x : V} (hx : x∈C) :
    C.erase x ∈ avoiding A T (j-1) :=
  avoid_subset good (erase_subset ..) ((card_erase_of_mem hx).trans (by rw [(mem_powersetCard.mp (mem_filter.mp good).1).2]))

theorem avoid_containing_one (A T : Finset V) (j : ℕ) (x : V) :
    ((avoiding A T j).filter (fun C => x∈C)).card ≤ (avoiding A T (j-1)).card := by
  apply card_le_card_of_injOn (fun C => C.erase x)
  · intro C h
    exact erase_avoids (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro C hc B hb eq
    calc C = insert x (C.erase x) := (insert_erase (mem_filter.mp hc).2).symm
         _ = insert x (B.erase x) := congrArg (insert x) eq
         _ = B := insert_erase (mem_filter.mp hb).2

theorem avoid_containing_two (A T : Finset V) (j : ℕ) {x y : V} (ne : x≠y) :
    ((avoiding A T j).filter (fun C => x∈C ∧ y∈C)).card ≤ (avoiding A T (j-2)).card := by
  let U := (avoiding A T j).filter (fun C => x∈C ∧ y∈C)
  have one : U.card ≤ ((avoiding A T (j-1)).filter (fun C => y∈C)).card := by
    apply card_le_card_of_injOn (fun C => C.erase x)
    · intro C h
      obtain ⟨good,hx,hy⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨erase_avoids good hx,mem_erase.mpr ⟨ne.symm,hy⟩⟩
    · intro C hc B hb eq
      calc C = insert x (C.erase x) := (insert_erase (mem_filter.mp hc).2.1).symm
           _ = insert x (B.erase x) := congrArg (insert x) eq
           _ = B := insert_erase (mem_filter.mp hb).2.1
  exact one.trans (by simpa only [Nat.sub_sub] using avoid_containing_one A T (j-1) y)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.avoid_subset
#print axioms Green51BalancedOmissions.erase_avoids
#print axioms Green51BalancedOmissions.avoid_containing_one
#print axioms Green51BalancedOmissions.avoid_containing_two
