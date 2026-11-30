import Green45AlmostPrimeRecurrence

/-! # A uniform finite lower count from reciprocal prime mass -/

namespace Green45AlmostPrimeMass

open Finset Green45AlmostPrimeRecurrence

noncomputable def primeMass (B : ℕ) : ℝ := ∑ p ∈ B.primesLE, (p : ℝ)⁻¹

theorem primeMass_nonneg (B : ℕ) : 0 ≤ primeMass B :=
  sum_nonneg fun _ _ => by positivity

/-- A dyadic floor loss at each adjoining step keeps every prime-counting
hypothesis on one interval, even when the prefix primes repeat. -/
theorem count_lower {B N : ℕ} {C : ℝ} (bp : 0 < B) (cp : 0 ≤ C)
    (base : ∀ n, B ≤ n → n ≤ N → C*n ≤ (n.primeCounting : ℝ)) (r : ℕ) :
    ∀ n : ℕ, B^(r+1) ≤ n → n ≤ N →
    C*n*(primeMass B)^r ≤ 2^r*((r+1).factorial : ℝ)*(witnesses (r+1) n).card := by
  induction r with
  | zero =>
    intro n low high
    simp only [zero_add, pow_one] at low
    have le : (n.primeCounting : ℝ) ≤ (witnesses 1 n).card := by
      exact_mod_cast (show n.primeCounting ≤ _ by simpa using card_le_card (primes_subset n))
    simpa using (base n low high).trans le
  | succ r ih =>
    intro n low high
    let H := primeMass B
    let K : ℝ := 2^r*((r+1).factorial : ℝ)
    have hH : 0 ≤ H := primeMass_nonneg B
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have one (p : ℕ) (hp : p ∈ B.primesLE) :
        (C*n*H^r)*(p:ℝ)⁻¹ ≤ 2*K*(witnesses (r+1) (n/p)).card := by
      obtain ⟨pb,pr⟩ := Nat.mem_primesLE.mp hp
      have small : B^(r+1) ≤ n/p := (Nat.le_div_iff_mul_le pr.pos).mpr <|
        (Nat.mul_le_mul_left (B^(r+1)) pb).trans (by simpa only [pow_succ B (r+1)] using low)
      have divpos : 0 < n/p := (pow_pos bp _).trans_le small
      have rem := Nat.mod_lt n pr.pos
      have eq := Nat.mod_add_div n p
      have bound : n ≤ 2*(n/p)*p := by
        have step : p ≤ p*(n/p) := by simpa using Nat.mul_le_mul_left p divpos
        nlinarith only [rem,eq,step]
      have ppos : (0:ℝ) < p := by exact_mod_cast pr.pos
      have cast : (n:ℝ) ≤ 2*((n/p : ℕ):ℝ)*p := by exact_mod_cast bound
      have x : (n:ℝ)*(p:ℝ)⁻¹ ≤ 2*((n/p:ℕ):ℝ) := by
        rw [← div_eq_mul_inv,div_le_iff₀ ppos]
        exact cast
      have step := ih (n/p) small ((Nat.div_le_self n p).trans high)
      calc
        _ = (C*H^r)*((n:ℝ)*(p:ℝ)⁻¹) := by ring
        _ ≤ (C*H^r)*(2*((n/p:ℕ):ℝ)) := mul_le_mul_of_nonneg_left x (by positivity)
        _ = 2*(C*((n/p:ℕ):ℝ)*H^r) := by ring
        _ ≤ _ := by dsimp [K,H] at *; linarith
    have cnt : (∑ p ∈ B.primesLE, ((witnesses (r+1) (n/p)).card : ℝ)) ≤
        (witnesses (r+1+1) n).card*((r+1+1:ℕ):ℝ) := by exact_mod_cast adjoin_prime (r+1) B n
    calc
      _ = ∑ p ∈ B.primesLE, (C*n*H^r)*(p:ℝ)⁻¹ := by
        rw [← mul_sum, pow_succ]; change _ = _ * primeMass B; ring
      _ ≤ ∑ p ∈ B.primesLE, 2*K*(witnesses (r+1) (n/p)).card := sum_le_sum one
      _ = (2*K)*(∑ p ∈ B.primesLE, ((witnesses (r+1) (n/p)).card : ℝ)) := (mul_sum ..).symm
      _ ≤ (2*K)*((witnesses (r+1+1) n).card*((r+1+1:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left cnt (by positivity)
      _ = _ := by simp only [K,pow_succ (2:ℝ) r,Nat.factorial_succ (r+1),Nat.cast_mul]; ring

end Green45AlmostPrimeMass

#print axioms Green45AlmostPrimeMass.primeMass
#print axioms Green45AlmostPrimeMass.primeMass_nonneg
#print axioms Green45AlmostPrimeMass.count_lower
