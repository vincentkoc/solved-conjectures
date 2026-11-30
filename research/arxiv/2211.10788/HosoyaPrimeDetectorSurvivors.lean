import HosoyaPolynomialPrimeDetectors
import LucasFibonacciSmoothBlocks

/-! An explicit logarithmic count of the heights that survive bounded prime testing. -/
namespace Arxiv.«2211.10788».PrimeObstruction
open Finset

noncomputable def primeSurvivors (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun y =>
    ∀ p : ℕ, p.Prime → p≤detectorCutoff X → ∃ n, lucasFibonacciSum n ≡ y [MOD p])

theorem primeSurvivors_card_le (X : ℕ) :
    (primeSurvivors X).card ≤ 2*((X^2).log2+1)+1 := by
  classical
  let I := range ((X^2).log2+1)
  have bounded {n : ℕ} (h : lucasFibonacciSum n≤X) : n∈I := by
    have hn := (two_pow_le_lucasFibonacciSum_sq n).trans (Nat.pow_le_pow_left h 2)
    have pos : X^2 ≠ 0 := by have := Nat.two_pow_pos n; omega
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 pos).mpr hn))
  have sub : primeSurvivors X ⊆ (I.image lucasFibonacciSum ∪ insert 3 (I.image lowerNeighborAtAddTwo)) := by
    intro y hy
    obtain ⟨hx,hit⟩ := mem_filter.mp hy
    have le : y≤X := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rcases (bounded_prime_moduli_iff le).mp hit with ⟨n,rfl⟩ | rfl | ⟨a,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (bounded le))
    · exact mem_union_right _ (mem_insert_self ..)
    · apply mem_union_right
      apply mem_insert_of_mem
      apply mem_image_of_mem
      apply bounded
      apply le_trans _ le
      simp only [lucasFibonacciSum,lowerNeighborAtAddTwo,Nat.fib_add_two]
      omega
  have h₁ := card_le_card sub
  have h₂ := card_union_le (I.image lucasFibonacciSum) (insert 3 (I.image lowerNeighborAtAddTwo))
  have h₃ := card_insert_le 3 (I.image lowerNeighborAtAddTwo)
  have h₄ : (I.image lucasFibonacciSum).card≤I.card := card_image_le
  have h₅ : (I.image lowerNeighborAtAddTwo).card≤I.card := card_image_le
  have hI : I.card=(X^2).log2+1 := card_range _
  omega

#print axioms primeSurvivors_card_le
end Arxiv.«2211.10788».PrimeObstruction
