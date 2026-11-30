import NearSquareSplitPrimeWeight
import NearSquareWindowMass

/-! A finite lower bound for the number of indices with a factor above a prescribed cutoff. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real

private theorem two_weight (A N : ℕ) : ∑ i ∈ range N,primeWeight (A+i) 2 ≤ N*log 2 := by
  have h (n : ℕ) : (nearValue n).factorization 2 ≤ 1 := by
    by_contra! bad
    have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [nearValue] : nearValue n ≠ 0)).mpr
      (show 2 ≤ (nearValue n).factorization 2 by omega)
    exact four_never_divides n d
  calc
    _ ≤ ∑ _i ∈ range N, log 2 := sum_le_sum fun i _ => by
      unfold primeWeight
      push_cast
      exact (mul_le_mul_of_nonneg_right (show ((nearValue (A+i)).factorization 2:ℝ) ≤ 1 by exact_mod_cast h _) (log_pos (by norm_num : (1:ℝ)<2)).le).trans_eq (one_mul _)
    _ = _ := by simp

private theorem unsplit_zero {p : ℕ} (hp : p.Prime) (two : p ≠ 2) (unsplit : p%4 ≠ 1)
    (n : ℕ) : primeWeight n p = 0 := by
  have nd : ¬ p ∣ nearValue n := by
    intro d
    let _ : Fact p.Prime := ⟨hp⟩
    have z := (ZMod.natCast_eq_zero_iff (n^2+1) p).mpr d
    push_cast at z
    have ne := ZMod.mod_four_ne_three_of_sq_eq_neg_one (add_eq_zero_iff_eq_neg.mp z)
    rcases hp.eq_two_or_odd with e|o <;> omega
  have h : (nearValue n).factorization p = 0 := by
    by_contra e
    exact nd ((hp.dvd_iff_one_le_factorization (by simp [nearValue])).mpr (Nat.one_le_iff_ne_zero.mpr e))
  simp [primeWeight,h]

theorem small_weight_bound (A N K : ℕ) :
    ∑ i ∈ range N, smallWeight (A+i) K ≤
      N*log 2+2*N*splitWeight K+2*K.primeCounting*log (nearValue (A+N)) := by
  classical
  let P := Nat.primesLE K
  let M := log (nearValue (A+N))
  let f := fun p : ℕ => 2*N*(log p/((p:ℝ)-1))
  have bound (p : ℕ) (hp : p ∈ P) : ∑ i ∈ range N,primeWeight (A+i) p ≤
      (if p=2 then (N:ℝ)*log 2 else 0)+(if p%4=1 then f p else 0)+2*M := by
    have prime := (Nat.mem_primesLE.mp hp).2
    have two := prime.two_le
    have pos : 0≤M := value_nonneg _
    by_cases eq : p=2
    · subst p
      simp only [ite_true,show ¬ 2%4=1 by decide,if_false,add_zero]
      linarith [two_weight A N]
    · rw [if_neg eq,zero_add]
      by_cases split : p%4=1
      · rw [if_pos split]
        change (∑ i ∈ range N, ((nearValue (A+i)).factorization p:ℝ)*log p) ≤ _
        rw [← sum_mul]
        exact odd_prime_weight A N prime (by omega)
      · simp [split,unsplit_zero prime eq split,pos]
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have term2 : ∑ p ∈ P,(if p=2 then (N:ℝ)*log 2 else 0) ≤ N*log 2 := by
    rw [sum_ite_eq']
    split <;> first | rfl | positivity
  have mainTerm : ∑ p ∈ P,(if p%4=1 then f p else 0) = 2*N*splitWeight K := by
    rw [← sum_filter]
    simp only [P,f,splitWeight,mul_sum]
  rw [mainTerm,show P.card=K.primeCounting from Nat.primesLE_card_eq_primeCounting _] at total
  unfold smallWeight
  rw [sum_comm]
  change _ ≤ _+2*K.primeCounting*M
  linarith

theorem finite_large_count (A N K : ℕ) (hN : 0<N) :
    2*N*log N-(2+2*log 2)*N-2*N*splitWeight K-
      2*K.primeCounting*log (nearValue (A+N)) ≤
        ((largeInputs A N K).card:ℝ)*log (nearValue (A+N)) := by
  linarith only [mass_lower A N hN,mass_partition A N K,small_weight_bound A N K]

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.small_weight_bound
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.finite_large_count

end PrimesAndPerfectSquares.PrimitiveFactors
