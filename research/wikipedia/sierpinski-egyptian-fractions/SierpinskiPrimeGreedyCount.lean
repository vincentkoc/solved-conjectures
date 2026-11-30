import SierpinskiResidualNumeratorCounts

/-! # The least possible first denominator for a prime input -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst

def first (p : ℕ) := p/5+1

def remainder (p : ℕ) := 5-p%5

theorem first_residue (p : ℕ) : 5*first p=p+remainder p := by
  unfold first remainder
  omega

theorem least_first {p x : ℕ} (hp : 0 < p) (hx : 0 < x) {v : ℕ × ℕ} (hv : v ∈ tails p x) :
    first p ≤ x := by
  obtain ⟨hy,hz,_,eq⟩ := hv
  have h : 1/(x:ℚ) < (5:ℚ)/p := by
    rw [eq]
    have a : (0:ℚ) < 1/(v.1:ℚ) := by positivity
    have b : (0:ℚ) < 1/(v.2:ℚ) := by positivity
    linarith
  have h' := (div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hp)).mp h
  simp only [one_mul] at h'
  have cmp : p < 5*x := by exact_mod_cast h'
  unfold first
  omega

theorem prime_remainder {p : ℕ} (hp : p.Prime) (large : 5 < p) :
    1 ≤ remainder p ∧ remainder p ≤ 4 ∧ (remainder p).Coprime (p*first p) := by
  have rem := Nat.mod_lt p (by decide : 0 < 5)
  have ne : p%5 ≠ 0 := fun eq ↦ by
    have dv := Nat.dvd_of_mod_eq_zero eq
    rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega
  have low : 1 ≤ remainder p := by unfold remainder;omega
  have high : remainder p ≤ 4 := by unfold remainder;omega
  have cp : (remainder p).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun dv ↦ (Nat.le_of_dvd low dv).not_gt (by omega))).symm
  have cx : (remainder p).Coprime (5*first p) := by
    rw [first_residue,Nat.coprime_add_self_right]
    exact cp
  exact ⟨low,high,cp.mul_right (cx.coprime_dvd_right (dvd_mul_left _ _))⟩

private theorem product_residue {n x t : ℕ} (rs : 5*x=n+t) (modulus : t=3 ∨ t=4)
    (cop : t.Coprime (n*x)) : (n*x)%t=5%t := by
  have cx := cop.coprime_dvd_right (dvd_mul_left x n)
  have sq : x^2%t=1 := by
    have hg : Nat.gcd t (x%t)=1 := by simpa [Nat.gcd_rec t x,Nat.gcd_comm] using cx.gcd_eq_one
    rcases modulus with rfl|rfl
    · have := Nat.mod_lt x (by decide : 0 < 3)
      rw [pow_two,Nat.mul_mod]
      interval_cases h:x%3 <;> norm_num [h] at *
    · have := Nat.mod_lt x (by decide : 0 < 4)
      rw [pow_two,Nat.mul_mod]
      interval_cases h:x%4 <;> norm_num [h] at *
  calc
    (n*x)%t=((n+t)*x)%t := by simp [add_mul]
    _ = (5*x^2)%t := by rw [←rs]; ring_nf
    _ = 5%t := by rw [Nat.mul_mod,sq,mul_one,Nat.mod_mod]

theorem prime_count {p : ℕ} (hp : p.Prime) (large : 5 < p) :
    let x := first p
    let t := remainder p
    let A := p*x
    let D : ℤ := (A^2).divisors.card
    (4:ℤ)*(tails p x).ncard =
      if t ≤ 2 then 2*(D+1) else if t=3 then D+bias A 3 else D-bias A 4 := by
  dsimp only
  obtain ⟨low,high,cop⟩ := prime_remainder hp large
  have hx : 0 < first p := by unfold first;omega
  have rs := first_residue p
  by_cases small : remainder p ≤ 2
  · rw [if_pos small]
    have c := one_two_count hp.pos hx rs (by omega) cop
    exact_mod_cast (show 4*(tails p (first p)).ncard=2*(((p*first p)^2).divisors.card+1) by omega)
  · rw [if_neg small]
    have mod : remainder p=3 ∨ remainder p=4 := by omega
    have h := three_four_count hp.pos hx rs mod cop (product_residue rs mod cop)
    rcases mod with eq|eq <;> simpa [eq,sub_eq_add_neg] using h

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.first_residue
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.least_first
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.prime_remainder
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.prime_count
