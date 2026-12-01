import Green97DominantPeriod

/-! Integer error bounds comparing the least-prime period with all competing periods. -/

namespace Green97PeriodGapEstimate

open Green97 Green97StabilizerInversion Green97DivisorPeriodCount Green97PeriodicQueensBound
open Green97DominantPeriod

theorem geometric_gap (p c d n : ℕ) (hn : n = p*d) (hnpos : 0 < n)
    (hd : 4*(p+1) ≤ d) (hc : (2*c)^(2*(p+1)) ≤ n) :
    (2*c)^d * (n^2 * n^(n/(p+1))) ≤ n^d := by
  let s := 2*(p+1)
  have he : d + (2+n/(p+1))*s ≤ d*s := by
    have ht := Nat.div_mul_le_self n (p+1)
    dsimp [s]
    nlinarith only [ht, hd, hn]
  apply (Nat.pow_le_pow_iff_left (n := s) (by dsimp [s]; omega)).mp
  calc
    _ = ((2*c)^s)^d * n^((2+n/(p+1))*s) := by rw [mul_pow, ← pow_add, ← pow_mul, ← pow_mul, mul_comm d s, pow_mul (2*c) s d]
    _ ≤ n^d * n^((2+n/(p+1))*s) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc d)
    _ = n^(d+(2+n/(p+1))*s) := (pow_add _ _ _).symm
    _ ≤ (n^d)^s := by rw [← pow_mul]; exact Nat.pow_le_pow_right hnpos he

theorem fixed_prime_gap (n p c d : ℕ) [NeZero n] (hn : 1 < n) (hp : n.minFac = p)
    (hnprod : n = d*p) (hd : 4*(p+1) ≤ d) (hcpos : 0 < c)
    (hc : (2*c)^(2*(p+1)) ≤ n) (ht : d^d ≤ c^d * numToroidalQueens d)
    (hk : 0 < numberOfSlopes p) :
    weight n d ≤ periodicCount n ∧
      2^d * (periodicCount n - weight n d) ≤ weight n d := by
  have pp : 0 < p := hp ▸ Nat.minFac_pos n
  have dp : 0 < d := by omega
  have hdiv : n/p = d := Nat.div_eq_of_eq_mul_left pp hnprod
  have hdiv' : n/d = p := Nat.div_eq_of_eq_mul_right dp hnprod
  obtain ⟨hl, hu⟩ := dominant_period n hn
  rw [hp, hdiv] at hl hu
  refine ⟨hl, ?_⟩
  have herr : periodicCount n - weight n d ≤ n^2 * n^(n/(p+1)) := by omega
  have bound := geometric_gap p c d n (hnprod.trans (mul_comm _ _)) (NeZero.pos n) hd hc
  have hweight : n^d ≤ c^d * weight n d := by
    rw [weight, hdiv']
    calc
      n^d = d^d*p^d := by conv_lhs => rw [hnprod, mul_pow]
      _ ≤ (c^d*numToroidalQueens d)*p^d := Nat.mul_le_mul_right _ ht
      _ = c^d*(numToroidalQueens d*p^d) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hcpos d)
  calc
    c^d * (2^d * (periodicCount n - weight n d)) = (2*c)^d * (periodicCount n - weight n d) := by
      rw [mul_pow, mul_comm (2^d) (c^d), mul_assoc]
    _ ≤ n^d := (Nat.mul_le_mul_left _ herr).trans bound
    _ ≤ _ := hweight

end Green97PeriodGapEstimate
