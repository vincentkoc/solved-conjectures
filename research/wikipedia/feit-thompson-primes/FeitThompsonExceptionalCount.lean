import FeitThompsonVariableSieve

/-! # A finite exceptional count for the original cyclotomic divisibility -/

open Finset
namespace FeitThompsonPrimeConjecture.PrimeRows

def exceptional (p N : ℕ) : Finset ℕ :=
  (range N).filter fun q => p<q ∧ q.Prime ∧ (q^p-1)/(q-1) ∣ (p^q-1)/(p-1)

/-- A prime argument with no certificate from a prime at most `z` smaller than itself. -/
def uncertified (p z N : ℕ) : Finset ℕ :=
  (range N).filter fun q => p<q ∧ q.Prime ∧
    ∀ ℓ ∈ z.primesLE, ℓ<q → ¬ℓ ∣ row q p

theorem exceptional_subset (p z N : ℕ) (hp : p.Prime) :
    exceptional p N ⊆ uncertified p z N := by
  intro q hq
  obtain ⟨ltN,ltq,pr,bad⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨ltN,ltq,pr,fun ℓ hl ltq hd =>
    small_factor_certificate hp pr (Nat.prime_of_mem_primesLE hl) ltq hd bad⟩

theorem original_type :
    (type_of% FeitThompsonPrimeConjecture.feit_thompson_primes) ↔
      ∀ p q : ℕ, p.Prime → q.Prime → p<q → ¬row q p ∣ row p q := Iff.rfl

def auxPrimes (p z : ℕ) := z.primesLE.filter fun ℓ => 2*p<ℓ

def rootCount (p ℓ : ℕ) := if p ∣ ℓ-1 then p else 1

noncomputable def mass (p z : ℕ) : ℝ :=
  ∏ ℓ ∈ auxPrimes p z, (1+(rootCount p ℓ:ℝ)/((ℓ:ℝ)-rootCount p ℓ))

theorem finite_uncertified_bound {p z N : ℕ} (hp : p.Prime) (hz : 1<z)
    (level : (z^(4*p))^4 ≤ N) :
    ((uncertified p z N).card:ℝ) ≤ z+1+6*(N:ℝ)/mass p z := by
  classical
  let A := (uncertified p z N).filter fun q => z<q
  have roots {ℓ : ℕ} (h : ℓ ∈ auxPrimes p z) :
      ℓ.Prime ∧ ℓ≤z ∧ (forbidden p ℓ).card ≤ p ∧ 2*p<ℓ := by
    obtain ⟨pr,big⟩ := mem_filter.mp h
    have hl := Nat.prime_of_mem_primesLE pr
    refine ⟨hl,Nat.le_of_mem_primesLE pr,?_,big⟩
    rw [local_card hp hl]
    split <;> first | exact le_rfl | exact hp.one_le
  have bound := variable_sieve hp.pos hz level (auxPrimes p z) (forbidden p) A (fun _ h => roots h)
    ((filter_subset ..).trans (filter_subset ..)) (fun q hq ℓ hℓ => by
      obtain ⟨exc,ltq⟩ := mem_filter.mp hq
      obtain ⟨_,_,pr,free⟩ := mem_filter.mp exc
      have lt := lt_of_le_of_lt (roots hℓ).2.1 ltq
      exact factor_free_avoids hp pr (roots hℓ).1 lt (free ℓ (mem_filter.mp hℓ).1 lt))
  have pm : (∏ ℓ ∈ auxPrimes p z,
      (1+((forbidden p ℓ).card:ℝ)/((ℓ:ℝ)-(forbidden p ℓ).card))) = mass p z := by
    apply prod_congr rfl
    intro ℓ hl
    rw [local_card hp (roots hl).1]
    rfl
  rw [pm] at bound
  have pos : 0 < mass p z := by
    rw [←pm]
    apply prod_pos
    intro ℓ hl
    obtain ⟨_,_,a,b⟩ := roots hl
    have d : (0:ℝ)<(ℓ:ℝ)-(forbidden p ℓ).card := sub_pos.mpr (by exact_mod_cast
      (by omega : (forbidden p ℓ).card<ℓ))
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg _) d.le)
  have incl : uncertified p z N ⊆ range (z+1) ∪ A := by
    intro q hq
    by_cases h : q≤z
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,by omega⟩)
  have count := (card_le_card incl).trans (card_union_le ..)
  rw [card_range] at count
  have count' : ((uncertified p z N).card:ℝ) ≤ (z:ℝ)+1+A.card := by exact_mod_cast count
  linarith only [count',(le_div_iff₀ pos).mpr bound]

theorem finite_exception_bound {p z N : ℕ} (hp : p.Prime) (hz : 1<z)
    (level : (z^(4*p))^4 ≤ N) :
    ((exceptional p N).card:ℝ) ≤ z+1+6*(N:ℝ)/mass p z := by
  exact (Nat.cast_le.mpr (card_le_card (exceptional_subset p z N hp))).trans
    (finite_uncertified_bound hp hz level)

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.finite_exception_bound
#print axioms FeitThompsonPrimeConjecture.PrimeRows.original_type
#print axioms FeitThompsonPrimeConjecture.PrimeRows.exceptional_subset
#print axioms FeitThompsonPrimeConjecture.PrimeRows.finite_uncertified_bound
