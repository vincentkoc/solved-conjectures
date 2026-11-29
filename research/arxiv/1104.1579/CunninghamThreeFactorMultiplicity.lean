import CunninghamThreeFactorWeights

/-! Turn the multiplicity-weighted inequality into a sum over distinct marked primes. -/
namespace CunninghamChain.ThreeFactor
open Finset
open scoped Classical

def cut (h : ℕ) := h^6-1

def band (h a b : ℕ) := (h^b-1).primesLE.filter fun p => h^a≤p

theorem mem_band {h a b q : ℕ} (hp : 0<h) : q∈band h a b ↔ q.Prime ∧ h^a≤q ∧ q<h^b := by
  have pos := pow_pos hp b
  rw [band,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hi,pr⟩,lo⟩
    exact ⟨pr,lo,by omega⟩
  · rintro ⟨pr,lo,hi⟩
    exact ⟨⟨by omega,pr⟩,lo⟩

theorem penalty_distinct {h n : ℕ} (hp : 0<h) (nz : n≠0)
    (simple : ∀ q∈n.primeFactors, q<h^16 → ¬q^2∣n) :
    (n.primeFactorsList.map (penalty h)).sum = ∑ q∈n.primeFactors,penalty h q := by
  rw [sum_list_map_count]
  refine sum_congr rfl ?_
  intro q hq
  have mem : q∈n.primeFactors := hq
  have pp := Nat.prime_of_mem_primeFactors mem
  by_cases small : q<h^16
  · have few : ¬2≤n.factorization q := fun hi =>
      simple q mem small ((pp.pow_dvd_iff_le_factorization nz).mpr hi)
    have one := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have eq : n.factorization q=1 := by omega
    simp [Nat.primeFactorsList_count_eq,eq]
  · have zero : penalty h q=0 := by
      have h₁ := Nat.pow_le_pow_right hp (by decide : 8≤16)
      have h₂ := Nat.pow_le_pow_right hp (by decide : 12≤16)
      simp [penalty,show ¬q<h^8 by omega,show ¬q<h^12 by omega,small]
    simp [zero]

/-- With no repeated marked prime, a rough successor outside P₃ incurs eight
units of penalty from its distinct prime divisors. -/
theorem distinct_penalty_ge_eight {h n : ℕ} (hh : 2≤h) (np : 0<n) (size : n≤2*h^48+1)
    (rough : ∀ q : ℕ, q.Prime → q∣n → h^6≤q)
    (simple : ∀ q∈n.primeFactors, q<h^16 → ¬q^2∣n) (many : 4≤n.primeFactorsList.length) :
    8≤∑ q∈n.primeFactors,penalty h q := by
  rw [←penalty_distinct (by omega : 0<h) np.ne' simple]
  exact penalty_ge_eight hh np size rough many

#print axioms mem_band
#print axioms penalty_distinct
#print axioms distinct_penalty_ge_eight
end CunninghamChain.ThreeFactor
