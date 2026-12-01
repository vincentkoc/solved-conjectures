import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Products with ordered prime divisors recover their indexing subsets.
At the largest differing index its prime cannot divide any smaller factor. -/
namespace Erdos478.ScalarPeaks
open Finset
variable {I : Type*} [LinearOrder I]

theorem tagged_products_injective (p b : I → ℕ) (prime : ∀ i,(p i).Prime)
    (pos : ∀ i,0<b i) (tag : ∀ i,p i∣b i) (earlier : ∀ i j,j<i → ¬p i∣b j) :
    Function.Injective (fun S : Finset I ↦ ∏ i∈S,b i) := by
  intro S T same
  change ∏ i∈S,b i=∏ i∈T,b i at same
  let C := S∩T
  let A := S\C
  let B := T\C
  have ac : (∏ i∈A,b i)*(∏ i∈C,b i)=∏ i∈S,b i := prod_sdiff inter_subset_left
  have bc : (∏ i∈B,b i)*(∏ i∈C,b i)=∏ i∈T,b i := prod_sdiff inter_subset_right
  have eq : ∏ i∈A,b i=∏ i∈B,b i := Nat.eq_of_mul_eq_mul_right
    (prod_pos fun i _ ↦ pos i) (ac.trans (same.trans bc.symm))
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
  by_contra ne
  have non : (A∪B).Nonempty := by
    by_contra h
    apply ne
    ext x
    constructor
    · intro hx
      by_contra ht
      exact h ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨hx,fun hc ↦ ht (mem_inter.mp hc).2⟩)⟩
    · intro hx
      by_contra hs
      exact h ⟨x,mem_union_right _ (mem_sdiff.mpr ⟨hx,fun hc ↦ hs (mem_inter.mp hc).1⟩)⟩
  let i := (A∪B).max' non
  have max' (j : I) (hj : j∈A∪B) : j≤i := le_max' _ _ hj
  have impossible (U V : Finset I) (iu : i∈U) (iv : i∉V) (le : ∀ j∈V,j≤i)
      (he : ∏ j∈U,b j=∏ j∈V,b j) : False := by
    have d : p i∣∏ j∈V,b j := he ▸ (tag i).trans (dvd_prod_of_mem b iu)
    obtain ⟨j,hj,div⟩ := ((prime i).prime.dvd_finsetProd_iff b).mp d
    exact earlier i j (lt_of_le_of_ne (le j hj) (fun e ↦ iv (e ▸ hj))) div
  rcases mem_union.mp ((A∪B).max'_mem non) with ha|hb
  · exact impossible A B ha (disjoint_left.mp dis ha) (fun j hj ↦ max' j (mem_union_right _ hj)) eq
  · exact impossible B A hb (disjoint_left.mp dis.symm hb) (fun j hj ↦ max' j (mem_union_left _ hj)) eq.symm

#print axioms tagged_products_injective
end Erdos478.ScalarPeaks
