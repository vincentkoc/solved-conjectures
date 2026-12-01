import HosoyaNeighborPrimeDigitValues

/-! The source prime-value questions stated on the canonical digit strings of primes. -/
namespace Arxiv.«2211.10788».DeterminantRows

theorem infinite_congr_tail (S T : Set ℕ) (b : ℕ) (h : ∀ p ≥ b,p∈S ↔ p∈T) :
    S.Infinite ↔ T.Infinite := by
  rw [Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
  constructor
  · intro unbounded n
    obtain ⟨p,hp,gt⟩:=unbounded (max n b)
    exact ⟨p,(h p (by omega)).mp hp,by omega⟩
  · intro unbounded n
    obtain ⟨p,hp,gt⟩:=unbounded (max n b)
    exact ⟨p,(h p (by omega)).mpr hp,by omega⟩

theorem upstream_iff_prime_digit_pairs :
    {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite ↔
    {p : ℕ | p.Prime ∧ upperWord p}.Infinite := by
  apply infinite_congr_tail _ _ 100
  intro p hp
  exact and_congr_right fun _=>upper_values_iff_digits hp

theorem lower_paper_iff_prime_digit_triples :
    {p : ℕ | p.Prime ∧ (p=3 ∨ ∃ m,p=lowerNeighborAtAddTwo m)}.Infinite ↔
    {p : ℕ | p.Prime ∧ lowerWord p}.Infinite := by
  apply infinite_congr_tail _ _ 100
  intro p hp
  change _ ∧ (_ ∨ _) ↔ _ ∧ _
  have ne : p≠3:=by omega
  simp only [ne,false_or]
  exact and_congr_right fun _=>lower_values_iff_digits hp

#print axioms upstream_iff_prime_digit_pairs
#print axioms lower_paper_iff_prime_digit_triples
end Arxiv.«2211.10788».DeterminantRows
