import Green23SplitModuli

/-! The product of the full prime powers that obstruct congruent primitive legs. -/

namespace Green23ObstructedPrimePart

open Green23SplitModuli

/-- Keep the full exponent of every prime outside the two split residue classes. -/
def exponents (m : ℕ) : ℕ →₀ ℕ := m.factorization.filter (fun p ↦ p % 8 ≠ 1 ∧ p % 8 ≠ 7)

def badPart (m : ℕ) : ℕ := (exponents m).prod (fun p e ↦ p^e)

theorem exponents_le (m : ℕ) : exponents m ≤ m.factorization := by
  intro p
  simp only [exponents, Finsupp.filter_apply]
  split <;> omega

theorem badPart_dvd (m : ℕ) : badPart m ∣ m := Nat.prod_pow_dvd_of_le_factorization (exponents_le m)

theorem badPart_positive {m : ℕ} (hm : 0 < m) : 0 < badPart m :=
  Nat.pos_of_dvd_of_pos (badPart_dvd m) hm

theorem badPart_factors (m : ℕ) : (badPart m).factorization = exponents m :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (exponents_le m)

theorem residual_valuation {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (p : ℕ) :
    (m / m.gcd d).factorization p = m.factorization p - d.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left m d), Nat.factorization_gcd hm.ne' hd.ne']
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  change m.factorization p - min (m.factorization p) (d.factorization p) = _
  omega

theorem badPart_dvd_iff {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    badPart m ∣ d ↔ Admissible (m / m.gcd d) := by
  let q := m / m.gcd d
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m d)) (Nat.gcd_pos_of_pos_left d hm)
  rw [← Nat.factorization_le_iff_dvd (badPart_positive hm).ne' hd.ne', badPart_factors]
  constructor
  · intro h p hp hdiv
    by_contra! hno
    have hh := h p
    simp only [exponents, Finsupp.filter_apply, if_pos hno] at hh
    have hv := hp.factorization_pos_of_dvd hq.ne' hdiv
    change 0 < (m / m.gcd d).factorization p at hv
    rw [residual_valuation hm hd] at hv
    omega
  · intro h p
    rw [exponents, Finsupp.filter_apply]
    split
    · rename_i hb
      by_cases hp : p.Prime
      · have hn : ¬ p ∣ q := fun hv ↦ hb.elim (fun h1 h7 ↦ (h p hp hv).elim h1 h7)
        have hz := Nat.factorization_eq_zero_of_not_dvd hn
        change (m / m.gcd d).factorization p = 0 at hz
        rw [residual_valuation hm hd] at hz
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime m hp]
        exact Nat.zero_le _
    · exact Nat.zero_le _

end Green23ObstructedPrimePart
