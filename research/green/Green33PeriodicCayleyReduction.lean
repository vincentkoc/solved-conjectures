import Green33CayleyEqualityBasis
import Green33NonperfectPeriodicDeficit

/-! The periodic obstruction for all size budgets reduces to the exact abelian Cayley Moore bound. -/
namespace Green33PerfectCayley
open Finset Green33AbelianDefect Green33PeriodicDeficit
open scoped Pointwise
def equalitySize (k:ℕ):Prop:=∃ n,k=2*n+1 ∧ perfectCayley n

theorem equality_implies_basis {k:ℕ} (h:equalitySize k) (H:ℕ) : occurs H k := by
  obtain ⟨n,rfl,G,g,f,d,S,zero,_,size,full,ord⟩:=h
  refine ⟨Fintype.card G,G,g,f,d,insert 0 S,full,by rw [card_insert_of_notMem zero,size],rfl,?_⟩
  rw [ord];nlinarith

theorem exact_reduction (H:ℕ) : ∃ L:ℕ,∀ k q:ℕ,L ≤ k → witness H k q → k^2+1=2*q → equalitySize k := by
  obtain ⟨L,cut⟩:=reflection_cutoff H
  refine ⟨L,?_⟩
  intro k q large w eq
  obtain ⟨G,g,f,d,A,full,sz,ord,cap⟩:=w
  have odd:Odd k := by
    rcases Nat.even_or_odd k with ⟨l,hh⟩|yes
    · rw [hh,show (l+l)^2=2*(2*l^2) by ring] at eq;omega
    · exact yes
  obtain ⟨n,id⟩:=odd
  obtain ⟨c,stable⟩:=cut G A (sz ▸ large) full (by rwa [sz,ord])
  refine ⟨n,id,reflected_perfect A c stable full n (sz.trans id) ?_⟩
  rw [ord]
  rw [id,show (2*n+1)^2+1=2*(2*n^2+2*n+1) by ring] at eq
  omega

/-- For each bounded deficit, upper Buck density zero reduces exactly to
the equality sizes of the even-degree abelian Cayley Moore bound. -/
theorem periodic_iff_perfect (H:ℕ) : PeriodicNull (occurs H) ↔ PeriodicNull equalitySize := by
  refine ⟨fun h=>h.mono (fun _ ex=>equality_implies_basis ex H),?_⟩
  intro cayley
  obtain ⟨L,large⟩:=exact_reduction H
  apply ((nonperfect_periodic H).union ((periodic_initial L).union cayley)).mono
  rintro k ⟨q,w⟩
  by_cases ex:k^2+1=2*q
  · right;rcases lt_or_ge k L with small|big
    · exact Or.inl small
    · exact Or.inr (large k q big w ex)
  · exact Or.inl ⟨q,w,ex⟩

/-- Conditional application of Leung and Zhou, Corollary 1.3:
an abelian Cayley graph of even degree at least six misses the Moore order. -/
theorem periodic_of_cayley_nonexistence (exclusion:∀ n:ℕ,3 ≤ n → ¬perfectCayley n) (H:ℕ) :
    PeriodicNull (occurs H) := by
  apply (periodic_iff_perfect H).mpr ((periodic_initial 6).mono ?_)
  rintro k ⟨n,id,yes⟩
  by_contra! big
  exact exclusion n (by omega) yes
#print axioms periodic_iff_perfect
#print axioms periodic_of_cayley_nonexistence
end Green33PerfectCayley
