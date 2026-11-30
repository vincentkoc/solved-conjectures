import AlmostPerfectMinusOneSpacing

/-! # A divisor at every scale, from a bound at each coprime split -/

open Nat
open scoped ArithmeticFunction.sigma
namespace AlmostPerfectNumbers.NegativeShift

private def Covers (c a : ℕ) : Prop :=
  ∀ y : ℝ, 1 ≤ y → y ≤ a → ∃ d : ℕ, d ∣ a ∧ d ≤ y ∧ y ≤ (c : ℝ) * d

private theorem covers_mul {a c p : ℕ} (h : Covers c a) (hp : 0 < p) (hs : p ≤ c * a) :
    Covers c (a * p) := by
  intro y hy hcap
  by_cases hya : y ≤ a
  · obtain ⟨d, hd, hdy, hcy⟩ := h y hy hya
    exact ⟨d, dvd_mul_of_dvd_left hd _, hdy, hcy⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  by_cases hyp : y < p
  · exact ⟨a, dvd_mul_right _ _, (lt_of_not_ge hya).le,
      hyp.le.trans (by exact_mod_cast hs)⟩
  have h1 : 1 ≤ y / p := (le_div_iff₀ hp').2 (by simpa using le_of_not_gt hyp)
  have h2 : y / p ≤ a := (div_le_iff₀ hp').2 (by simpa using hcap)
  obtain ⟨d, hd, hdy, hcy⟩ := h _ h1 h2
  refine ⟨d*p, mul_dvd_mul hd (dvd_refl p), ?_, ?_⟩
  · simpa using (le_div_iff₀ hp').1 hdy
  · simpa [mul_assoc] using (div_le_iff₀ hp').1 hcy

private theorem covers_mul_pow {a c p : ℕ} (h : Covers c a) (hp : 0 < p)
    (hs : p ≤ c * a) (k : ℕ) : Covers c (a * p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    apply covers_mul ih hp
    have hpow : 1 ≤ p^k := Nat.one_le_pow _ _ hp
    exact hs.trans (Nat.mul_le_mul_left c (by simpa using Nat.mul_le_mul_left a hpow))

/-- The prime-spacing argument only needs a bound at coprime splits of this integer. -/
theorem divisors_at_scale {c n : ℕ} (hn : n ≠ 0) (hc : 1 ≤ c)
    (spacing : ∀ a b : ℕ, n=a*b → a.Coprime b → 1<b → b.minFac≤c*a)
    (y : ℝ) (hy : 1≤y) (hyn : y≤n) :
    ∃ d : ℕ, d∣n ∧ d≤y ∧ y≤(c:ℝ)*d := by
  have aux (b a : ℕ) (hab : a.Coprime b) (hm : n = a*b) (ha : Covers c a) :
      Covers c n := by
    induction b using Nat.strong_induction_on generalizing a with
    | h b ih =>
      have hb0 : b ≠ 0 := by rintro rfl; simp [hm] at hn
      by_cases hb : b = 1
      · simpa [hm,hb] using ha
      let p := b.minFac
      have hp : p.Prime := Nat.minFac_prime hb
      let k := b.factorization p
      let t := b / p^k
      have hprod : p^k * t = b := Nat.ordProj_mul_ordCompl_eq_self b p
      have hk : 0 < k := hp.factorization_pos_of_dvd hb0 (Nat.minFac_dvd b)
      have hlt : t < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (one_lt_pow₀ hp.one_lt hk.ne')
      have hcop : (a*p^k).Coprime t := Nat.Coprime.mul_left
        (hab.coprime_dvd_right (Nat.ordCompl_dvd b p)) ((Nat.coprime_ordCompl hp hb0).pow_left _)
      have hs : p ≤ c*a := spacing a b hm hab (by omega)
      exact ih t hlt (a*p^k) hcop (by rw [mul_assoc,hprod,← hm]) (covers_mul_pow ha hp.pos hs k)
  have hstart : Covers c 1 := by
    intro z hz h1
    have he : z = 1 := le_antisymm (by simpa using h1) hz
    refine ⟨1, dvd_rfl, by simp [he], ?_⟩
    simpa [he] using (show (1:ℝ) ≤ c by exact_mod_cast hc)
  exact aux n 1 (Nat.coprime_one_left _) (by simp) hstart y hy hyn

theorem negative_shift_divisor {n : ℕ} (hn : 0<n) (shift : n∣σ 1 n+1)
    {y : ℝ} (hy : 1≤y) (hyn : y≤n) :
    ∃ d : ℕ, d∣n ∧ d≤y ∧ y≤((2*n.divisors.card^2:ℕ):ℝ)*d := by
  have pos : 0<n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors_self n hn.ne'⟩
  apply divisors_at_scale (c:=2*n.divisors.card^2) hn.ne' (Nat.one_le_of_lt (by positivity))
  · intro a b eq cop bp
    have ap : 0<a := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [eq,z] at hn
    rw [eq] at shift ⊢
    exact prime_spacing ap bp cop shift
  · exact hy
  · exact hyn

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.divisors_at_scale
#print axioms AlmostPerfectNumbers.NegativeShift.negative_shift_divisor
