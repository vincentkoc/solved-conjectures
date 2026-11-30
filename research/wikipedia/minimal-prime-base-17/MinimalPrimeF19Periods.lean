import FormalConjectures.Wikipedia.MinimalPrime
import Mathlib.FieldTheory.Finite.Basic

/-! # Periods of the pinned base-seventeen family -/

namespace MinimalPrime.F19Blocks

def term (k : ℕ) : ℕ :=
  15*17^(k+1)+17^k+∑ i ∈ Finset.range k, 9*17^i

theorem original_type : (type_of% MinimalPrime.base_seventeen_f19_family_minimal_prime_question) ↔
    ∃ k : ℕ, IsMinimalPrimeInBase 17 (term k) := Iff.rfl

theorem scaled (k : ℕ) : 16*term k+9=4105*17^k := by
  have geo : 16*(∑ i ∈ Finset.range k, 9*17^i)+9=9*17^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  unfold term
  rw [pow_succ]
  linarith

theorem term_succ (k : ℕ) : term (k+1)=17*term k+9 := by
  have b := scaled (k+1)
  rw [pow_succ] at b
  linarith only [scaled k,b]

theorem term_gt (k : ℕ) : k+1<term k := by
  induction k with
  | zero => norm_num [term]
  | succ k ih => rw [term_succ]; omega

theorem term_coprime (k : ℕ) : Nat.Coprime 17 (term k) := by
  rw [(by decide : Nat.Prime 17).coprime_iff_not_dvd]
  cases k with
  | zero => decide
  | succ k => rw [term_succ,Nat.dvd_add_right (dvd_mul_right 17 _)]; decide

/-- A period valid at every index, independently of the starting term. -/
theorem term_period {M : ℕ} (hm : Nat.Coprime 17 M) (n t : ℕ) :
    term (n+(16*M).totient*t) ≡ term n [MOD M] := by
  have hcp : Nat.Coprime 17 (16*M) := Nat.coprime_mul_iff_right.mpr ⟨by decide,hm⟩
  have pow := (Nat.ModEq.pow_totient hcp).pow t
  have both : 16*term (n+(16*M).totient*t)+9 ≡ 16*term n+9 [MOD 16*M] := by
    rw [scaled,scaled,pow_add,pow_mul]
    simpa only [one_pow,mul_one,mul_assoc] using pow.mul_left (4105*17^n)
  exact Nat.ModEq.mul_left_cancel' (by decide : 16≠0) (Nat.ModEq.add_right_cancel' 9 both)

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.original_type
#print axioms MinimalPrime.F19Blocks.scaled
#print axioms MinimalPrime.F19Blocks.term_succ
#print axioms MinimalPrime.F19Blocks.term_gt
#print axioms MinimalPrime.F19Blocks.term_coprime
#print axioms MinimalPrime.F19Blocks.term_period
