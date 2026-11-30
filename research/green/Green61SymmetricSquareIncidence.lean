import Green61SquareBasisMoment

/-! # Symmetric representations keep both orientations away from the diagonal -/

open Finset Green61CommonNeighbourCounts Green61SelectedSquareEdges
open Green61SquareBasisMoment Green61SquareDifferenceDivisors
open scoped Classical Pointwise

namespace Green61SymmetricSquareIncidence

def reverse (T : Finset (ℕ × ℕ)) := T.image Prod.swap
def overlap (T : Finset (ℕ × ℕ)) := T ∩ reverse T

theorem doubled (T : Finset (ℕ × ℕ)) :
    (T ∪ reverse T).card + (overlap T).card = 2*T.card := by
  rw [overlap,card_union_add_card_inter,reverse,card_image_of_injective _ Prod.swap_injective]
  omega

theorem diagonal (T : Finset (ℕ × ℕ)) (unique : Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) (T : Set _))
    (p : ℕ × ℕ) (hp : p ∈ overlap T) : p.1 = p.2 := by
  obtain ⟨inside,other⟩ := mem_inter.mp hp
  obtain ⟨q,hq,eq⟩ := mem_image.mp other
  have same : q = p := unique hq inside (by rw [←eq]; exact Nat.add_comm ..)
  have flip : p.swap=p := same ▸ eq
  exact (congrArg Prod.snd flip)

theorem diagonal_size (T : Finset (ℕ × ℕ)) (A : Finset ℕ) (sub : T ⊆ A ×ˢ A)
    (unique : Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) (T : Set _)) :
    (overlap T).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (sub (mem_inter.mp hp).1)).1
  · intro p hp q hq eq
    exact Prod.ext eq ((diagonal T unique p hp).symm.trans (eq.trans (diagonal T unique q hq)))

theorem doubled_basis (n : ℕ) (A : Finset ℕ) (cover : (Icc 1 n).image (·^2) ⊆ A+A) :
    ∃ t ≤ min n A.card, (2*n-t)^2 ≤ A.card * ((2*n-t) + ∑ a ∈ A, ∑ c ∈ A.erase a, weight n a c) := by
  obtain ⟨T,sub,size,hits,unique⟩ := choose_edges n A A cover
  let U := T ∪ reverse T
  have desc {p : ℕ × ℕ} (hp : p ∈ U) : p ∈ T ∨ p.swap ∈ T := by
    rcases mem_union.mp hp with inside | other
    · exact Or.inl inside
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp other
      exact Or.inr hv
  have subU : U ⊆ A ×ˢ A := by
    intro p hp
    rcases desc hp with inside | flip
    · exact sub inside
    · obtain ⟨h,k⟩ := mem_product.mp (sub flip)
      exact mem_product.mpr ⟨k,h⟩
  let R := fun a b => (a,b) ∈ U
  have onlySquares (a b : ℕ) (h : R a b) : hit n a b := by
    rcases desc h with inside | flip
    · exact hits (a,b) inside
    · simpa only [Prod.swap, Nat.add_comm b a,hit] using hits (b,a) flip
  have cardU : U.card = 2*n-(overlap T).card := by
    have eq := doubled T
    rw [size] at eq
    dsimp [U]
    omega
  have count : edges A A R = 2*n-(overlap T).card := (entries A A U subU).trans cardU
  have off := weighted A A R (weight n) (fun a _ c _ ne => filtered_common n A R onlySquares ne)
  refine ⟨(overlap T).card,le_min ?_ (diagonal_size T A sub unique),?_⟩
  · rw [←size]
    exact card_le_card inter_subset_left
  · simpa only [count] using off

#print axioms doubled
#print axioms diagonal
#print axioms diagonal_size
#print axioms doubled_basis

end Green61SymmetricSquareIncidence
