import Green51ForcedSmallPrimeFailures
import Green51PrimeCardinalityColumns

/-! # Four forbidden columns among squarefree products of two primes -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Green51PrimeTupleSpectra Green51OrdinaryPrimeSpectra Green51PossibleRootFibres
open Green51RootSizeSieve
open scoped Classical

def forbiddenPrimes : Finset ℕ := {2,3,5,7}

theorem distinct_product {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q) :
    Squarefree (p*q) ∧ (p*q).primeFactors.card=2 := by
  have cp := (Nat.coprime_primes pp qp).mpr diff
  refine ⟨(Nat.squarefree_mul cp).mpr ⟨pp.squarefree,qp.squarefree⟩,?_⟩
  rw [cp.primeFactors_mul,pp.primeFactors,qp.primeFactors]
  simp [diff]

theorem forbidden_column {p : ℕ} (hp : p∈forbiddenPrimes) :
    p.Prime ∧ p∈small ∧ ¬ Allowed p := by
  simp only [forbiddenPrimes,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [small,Allowed]

def columns (X : ℕ) := forbiddenPrimes.biUnion (primeColumn X)

theorem included (X : ℕ) : columns X ⊆ failed 2 X := by
  intro z hz
  obtain ⟨p,hit,hz⟩ := mem_biUnion.mp hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  obtain ⟨mem,large⟩ := mem_filter.mp hq
  obtain ⟨ub,qp⟩ := Nat.mem_primesLE.mp mem
  obtain ⟨pp,sm,no⟩ := forbidden_column hit
  have ⟨sf,ct⟩ := distinct_product pp qp (by have := (small_range sm).2; omega)
  have below := (Nat.le_div_iff_mul_le pp.pos).mp ub
  exact mem_filter.mpr ⟨mem_range.mpr (by rw [mul_comm]; omega),sf,ct,
    forbidden_split pp.two_le qp.two_le no⟩

theorem column_bounds (X : ℕ) :
    (columns X).card ≤ ∑ s∈forbiddenPrimes,(X/s).primeCounting ∧
      ∑ s∈forbiddenPrimes,(X/s).primeCounting ≤ (columns X).card+36 := by
  have pair : (forbiddenPrimes : Set ℕ).PairwiseDisjoint (primeColumn X) := by
    intro s hs t ht neq
    exact columns_disjoint X (forbidden_column hs).2.1 (forbidden_column ht).2.1 neq
  have eq := card_biUnion pair
  change (forbiddenPrimes.biUnion _).card ≤ _ ∧ _ ≤ (forbiddenPrimes.biUnion _).card+36
  rw [eq]
  constructor
  · apply sum_le_sum
    intro s _
    unfold primeColumn
    exact (card_image_le.trans (card_filter_le ..)).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  · have total := sum_le_sum (s:=forbiddenPrimes) (fun s hs =>
      column_lower X (forbidden_column hs).2.1)
    have four : forbiddenPrimes.card=4 := by decide
    simpa [sum_add_distrib,four] using total

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.forbiddenPrimes
#print axioms Green51SemiprimeReadouts.distinct_product
#print axioms Green51SemiprimeReadouts.forbidden_column
#print axioms Green51SemiprimeReadouts.columns
#print axioms Green51SemiprimeReadouts.included
#print axioms Green51SemiprimeReadouts.column_bounds
