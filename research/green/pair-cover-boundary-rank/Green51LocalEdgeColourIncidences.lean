import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # A vertex sees many colours when disjoint complete-graph edges have different colours -/

open scoped Pointwise

open Finset
open scoped BigOperators
namespace Green51BoundaryRank

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

theorem cover_budget (T : Finset V) (L : V → Finset V) (b : ℕ)
    (size : ∀ i∈T,(L i).card≤ b)
    (cover : ∀ i∈T,∀ j∈T,i≠j → j∈L i ∨ i∈L j) :
    T.card≤2*b+1 := by
  classical
  let P := T.biUnion (fun i => ({i}:Finset V) ×ˢ L i)
  have pc : P.card≤ T.card*b := calc
    P.card ≤ ∑ i∈T,(({i}:Finset V) ×ˢ L i).card := card_biUnion_le
    _ ≤ ∑ i∈T,b := sum_le_sum (fun i hi => by simpa using size i hi)
    _ = T.card*b := by simp
  have incl : T.offDiag⊆P∪P.image Prod.swap := by
    rintro ⟨i,j⟩ h
    obtain ⟨it,jt,ij⟩ := mem_offDiag.mp h
    rcases cover i it j jt ij with z|z
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,it,mem_product.mpr ⟨mem_singleton_self _,z⟩⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨(j,i),?_,rfl⟩)
      exact mem_biUnion.mpr ⟨j,jt,mem_product.mpr ⟨mem_singleton_self _,z⟩⟩
  have h := (card_le_card incl).trans (card_union_le _ _)
  have im : (P.image Prod.swap).card≤ P.card := card_image_le
  rw [offDiag_card] at h
  by_contra! large
  have pos : 0< T.card := by omega
  have strict := Nat.mul_lt_mul_of_pos_left (show 2*b< T.card-1 by omega) pos
  rw [Nat.mul_sub,Nat.mul_one] at strict
  have eq : T.card*(2*b)=T.card*b+T.card*b := by ring
  omega

theorem colour_budget (T : Finset V) (q : V → V → K) (sym : ∀ i j,q i j=q j i)
    (u : ℕ) (localBound : ∀ i∈T,((T.erase i).image (q i)).card≤ u)
    (meet : ∀ i∈T,∀ j∈T,i≠j → ∀ a∈T,∀ b∈T,a≠b → q i j=q a b →
      i=a ∨ i=b ∨ j=a ∨ j=b) :
    T.card≤4*u+1 := by
  classical
  let Seen (z : K) := ∃ i∈T,∃ j∈T,i≠j ∧ q i j=z
  have get {z} (hz : Seen z) : ∃ P : Finset V,P.card≤2 ∧
      ∀ i∈T,∀ j∈T,i≠j → q i j=z → i∈P ∨ j∈P := by
    obtain ⟨a,at',b,bt,ab,eq⟩ := hz
    refine ⟨{a,b},(card_pair ab).le,?_⟩
    intro i it j jt ij h
    rcases meet i it j jt ij a at' b bt ab (h.trans eq.symm) with h|h|h|h <;> simp [h]
  let rep (z : K) := if h : Seen z then Classical.choose (get h) else ∅
  have small (z : K) : (rep z).card≤2 := by
    by_cases h : Seen z
    · simpa [rep,h] using (Classical.choose_spec (get h)).1
    · simp [rep,h]
  let L (i : V) := ((T.erase i).image (q i)).biUnion rep
  have limit (i) (it : i∈T) : (L i).card≤ u*2 := calc
    (L i).card ≤ ∑ z∈(T.erase i).image (q i),(rep z).card := card_biUnion_le
    _ ≤ ∑ _z∈(T.erase i).image (q i),2 := sum_le_sum (fun z _ => small z)
    _ ≤ u*2 := by simpa using Nat.mul_le_mul_right 2 (localBound i it)
  have c := cover_budget T L (u*2) limit (by
    intro i it j jt ij
    let z := q i j
    have h : Seen z := ⟨i,it,j,jt,ij,rfl⟩
    have pick : i∈rep z ∨ j∈rep z := by simpa [rep,h] using (Classical.choose_spec (get h)).2 i it j jt ij rfl
    rcases pick with a|b
    · exact Or.inr (mem_biUnion.mpr ⟨z,mem_image.mpr ⟨i,mem_erase.mpr ⟨ij,it⟩,sym j i⟩,a⟩)
    · exact Or.inl (mem_biUnion.mpr ⟨z,mem_image.mpr ⟨j,mem_erase.mpr ⟨ij.symm,jt⟩,rfl⟩,b⟩))
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.cover_budget
#print axioms Green51BoundaryRank.colour_budget
