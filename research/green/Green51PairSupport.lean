import Green51TenDimensions

/-! # Unique unordered pair supports outside linear three-space configurations -/

open Finset Green51TenDimensions
open scoped Classical Pointwise

namespace Green51PairSupport

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]

/-- Adjoining a label outside both pairs turns equal pair sums into equal triple sums. -/
theorem pair_support_eq {A S T : Finset G} (large : 5 ≤ A.card) (avoid : ¬FlatAt A 0)
    (sa : S ⊆ A) (ta : T ⊆ A) (s2 : S.card = 2) (t2 : T.card = 2)
    (sum : (∑ x ∈ S, x) = ∑ x ∈ T, x) : S = T := by
  have small := card_union_le S T
  have outside : ¬A ⊆ S ∪ T := fun sub => by have le := card_le_card sub; omega
  obtain ⟨a, ha, notin⟩ := not_subset.mp outside
  obtain ⟨hs, ht⟩ := notMem_union.mp notin
  have mem {U : Finset G} (ua : U ⊆ A) (u2 : U.card = 2) (un : a ∉ U) :
      insert a U ∈ A.powersetCard 1 ∪ A.powersetCard 3 :=
    mem_union_right _ (mem_powersetCard.mpr
      ⟨insert_subset ha ua, by rw [card_insert_of_notMem un, u2]⟩)
  have inj := Green51SparseDimensions.odd_sum_inj A large (fun h => avoid ((flat_zero A).mpr h))
  have eq := inj (mem sa s2 hs) (mem ta t2 ht) (by
    change (∑ x ∈ insert a S, x) = ∑ x ∈ insert a T, x
    rw [sum_insert hs, sum_insert ht]
    exact congrArg (a + ·) sum)
  simpa only [erase_insert hs, erase_insert ht] using congrArg (fun R : Finset G => R.erase a) eq

theorem pair_eq {A : Finset G} (large : 5 ≤ A.card) (avoid : ¬FlatAt A 0)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ab : a ≠ b) (cd : c ≠ d) (sum : a + b = c + d) : ({a, b} : Finset G) = {c, d} :=
  pair_support_eq large avoid (insert_subset ha (singleton_subset_iff.mpr hb))
    (insert_subset hc (singleton_subset_iff.mpr hd)) (card_pair ab) (card_pair cd)
    (by simpa only [sum_pair ab, sum_pair cd] using sum)

end Green51PairSupport
#print axioms Green51PairSupport.pair_support_eq
#print axioms Green51PairSupport.pair_eq
