import Green51UniformRootCounts
import Green51SparseAttainingRows

/-! # A binomial upper bound from the sizes of the two root fibres -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Green51ExceptionalRoots Green51RootScarcity Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem card_eligible {g : V×V×V} {k : ℕ} {D : Finset V} (hd : D∈eligibleRows g k) : D.card≤ k/4 := by
  unfold eligibleRows at hd
  split at hd
  · obtain ⟨d,hd,hD⟩ := mem_biUnion.mp hd
    obtain ⟨_,c,hc,_,eq⟩ := mem_filter.mp hd
    have size := (mem_filter.mp hD).2.2
    have h := (Nat.mul_le_mul_right d (show 4≤ c from hc)).trans_eq eq
    omega
  · simp at hd

theorem short_binomial (d : ℕ) (small : d≤ Fintype.card V/2) :
    (shortSets V d).card ≤ (d+1)*(Fintype.card V).choose d := by
  unfold shortSets
  apply (card_biUnion_le ..).trans
  have upper (i : ℕ) (hi : i∈range (d+1)) :
      ((univ : Finset V).powersetCard i).card ≤ (Fintype.card V).choose d := by
    simp only [card_powersetCard,card_univ]
    exact half_monotone (by simpa using hi) small
  simpa using sum_le_sum upper

theorem sparse_count_upper {k : ℕ} (hk : 0 < k) (large : 1 < Fintype.card V)
    (size : k/4 ≤ Fintype.card V/2) :
    (irregularRows V k).card ≤ (k.sqrt+1)*(Fintype.card V)^k.sqrt*(k/4+1)*(Fintype.card V).choose (k/4) := by
  let C := shortSets V k.sqrt
  let D := shortSets V (k/4)
  have inc : irregularRows V k ⊆ (C×ˢD).image (fun z => z.1+z.2) := by
    intro B hb
    obtain ⟨X,Y,g,hx,hy,eq⟩ := row_witness hk large hb
    exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,mem_biUnion.mpr ⟨Y.card,
      mem_range.mpr (by have h := card_eligible hy; omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩,eq⟩
  have bound := (card_le_card inc).trans card_image_le
  rw [card_product] at bound
  exact bound.trans ((Nat.mul_le_mul (shortSets_card V _) (short_binomial (V:=V) _ size)).trans_eq (by ring))

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.card_eligible
#print axioms Green51SparseRootEntropy.short_binomial
#print axioms Green51SparseRootEntropy.sparse_count_upper
