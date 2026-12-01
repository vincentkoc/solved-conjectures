import FormalConjectures.GreensOpenProblems.«58»

/-! Prime sums create a matching at each sieving prime, including the exceptional sum equal to it. -/

namespace Green58PrimeSumMatching
open Finset
open scoped Pointwise

theorem prime_sum_iff {p a b : ℕ} (hp : p.Prime) (hs : (a+b).Prime) :
    p ∣ a+b ↔ a+b=p := by
  constructor
  · intro h
    exact ((Nat.dvd_prime hs).mp h).resolve_left hp.ne_one |>.symm
  · rintro h
    rw [h]

def matchCount (A B : Finset ℕ) (p : ℕ) : ℕ :=
  ∑ a ∈ A, (B.filter fun b => p ∣ a+b).card

theorem row_bound {p a : ℕ} (B : Finset ℕ) (hp : p.Prime)
    (prime : ∀ b ∈ B, (a+b).Prime) :
    (B.filter fun b => p ∣ a+b).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨bB,db⟩ := mem_filter.mp hb
  obtain ⟨cB,dc⟩ := mem_filter.mp hc
  have s := (prime_sum_iff hp (prime b bB)).mp db
  have t := (prime_sum_iff hp (prime c cB)).mp dc
  omega

theorem transpose (A B : Finset ℕ) (p : ℕ) : matchCount A B p = matchCount B A p := by
  simp only [matchCount, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [add_comm a b]

theorem size_bound {p : ℕ} (A B : Finset ℕ) (hp : p.Prime)
    (prime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime) :
    matchCount A B p ≤ min A.card B.card := by
  have left (U V : Finset ℕ) (h : ∀ u ∈ U, ∀ v ∈ V, (u+v).Prime) :
      matchCount U V p ≤ U.card := by
    calc
      _ ≤ ∑ _u ∈ U, 1 := sum_le_sum fun u hu => row_bound V hp (h u hu)
      _ = _ := by simp
  refine le_min (left A B prime) ?_
  rw [transpose]
  exact left B A fun b hb a ha => by simpa [add_comm] using prime a ha b hb

#print axioms Green58PrimeSumMatching.prime_sum_iff
#print axioms Green58PrimeSumMatching.matchCount
#print axioms Green58PrimeSumMatching.row_bound
#print axioms Green58PrimeSumMatching.transpose
#print axioms Green58PrimeSumMatching.size_bound

end Green58PrimeSumMatching
