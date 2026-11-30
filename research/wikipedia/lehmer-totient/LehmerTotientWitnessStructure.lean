import FormalConjectures.Wikipedia.LehmerTotient

/-! # Composite witnesses for Lehmer's totient problem -/

namespace LehmerTotient.WitnessCounts

def IsWitness (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ n.totient ∣ n-1

theorem original_type : (type_of% LehmerTotient.lehmer_totient) ↔ ∃ n, IsWitness n := by
  simp only [IsWitness,Nat.prime_iff]

theorem witness_coprime {n : ℕ} (hn : IsWitness n) : n.Coprime n.totient := by
  have nz := hn.1
  have h := (Nat.coprime_self_sub_right (m:=1) (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right n)
  exact h.of_dvd_right hn.2.2

theorem witness_squarefree {n : ℕ} (hn : IsWitness n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp twice
  have hd := Nat.totient_dvd_of_dvd twice
  rw [←pow_two,Nat.totient_prime_pow_succ hp 1,pow_one] at hd
  have pd := (dvd_mul_right p (p-1)).trans hd
  have pn := (dvd_mul_right p p).trans twice
  exact hp.not_dvd_one ((witness_coprime hn).gcd_eq_one ▸ Nat.dvd_gcd pn pd)

theorem multiple_index {n : ℕ} (hn : IsWitness n) :
    ∃ k ≥ 2, n = k*n.totient+1 := by
  obtain ⟨nz,comp,div⟩ := hn
  obtain ⟨k,hk⟩ := div
  have hne := (Nat.totient_eq_iff_prime (by omega : 0 < n)).not.mpr comp
  refine ⟨k,?_,?_⟩
  · by_contra! h
    interval_cases k <;> simp_all
    omega
  · rw [mul_comm]
    omega

theorem divisor_residue {d n : ℕ} (hn : IsWitness n) (h : d ∣ n) :
    n ≡ 1 [MOD d.totient] := by
  exact ((Nat.modEq_iff_dvd' (by have := hn.1;omega : 1 ≤ n)).mpr
    ((Nat.totient_dvd_of_dvd h).trans hn.2.2)).symm

/-- A proper prefix of the factorization lies strictly below its target
totient ratio. The integer excess is at least one. -/
theorem cofactor_excess {d m k : ℕ} (dm : IsWitness (d*m)) (hm : 1 < m)
    (hk : 2 ≤ k) (eq : d*m = k*(d*m).totient+1) : d+1 ≤ k*d.totient := by
  have dp : 0 < d := by
    have := dm.1
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at this
  have cop := Nat.coprime_of_squarefree_mul (witness_squarefree dm)
  rw [Nat.totient_mul cop] at eq
  by_cases one : d=1
  · simpa [one] using hk
  have mt := Nat.totient_lt m hm
  by_contra! h
  have small : k*d.totient ≤ d := by omega
  have bound := Nat.mul_le_mul_right m.totient small
  have two : 2 ≤ d := by omega
  nlinarith only [eq,bound,two,Nat.mul_le_mul_left d (show m.totient+1 ≤ m from mt)]

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.original_type
#print axioms LehmerTotient.WitnessCounts.witness_coprime
#print axioms LehmerTotient.WitnessCounts.witness_squarefree
#print axioms LehmerTotient.WitnessCounts.multiple_index
#print axioms LehmerTotient.WitnessCounts.divisor_residue
#print axioms LehmerTotient.WitnessCounts.cofactor_excess
