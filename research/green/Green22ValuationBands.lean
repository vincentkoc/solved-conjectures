import Mathlib

/-! # Dyadic bands for the two-adic valuation of a sum and a product -/

namespace Green22ValuationBands

def v (n : ℕ) := n.factorization 2

theorem pow_dvd {n k : ℕ} (hn : 0 < n) : 2^k ∣ n ↔ k ≤ v n :=
  Nat.prime_two.pow_dvd_iff_le_factorization hn.ne'

theorem v_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : v (x*y) = v x + v y := by
  simp [v, Nat.factorization_mul hx.ne' hy.ne']

theorem v_le_log {n : ℕ} (hn : 0 < n) : v n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd hn ((pow_dvd hn).2 (le_refl _)))

theorem v_add_of_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hlt : v x < v y) :
    v (x+y) = v x := by
  have hz : 0 < x+y := by omega
  apply le_antisymm
  · by_contra! hh
    have hc := (pow_dvd hz).2 (Nat.succ_le_of_lt hh)
    have hb := (pow_dvd hy).2 (Nat.succ_le_of_lt hlt)
    have ha : 2 ^ (v x + 1) ∣ x := (Nat.dvd_add_iff_left hb).2 hc
    have := (pow_dvd hx).1 ha
    omega
  · exact (pow_dvd hz).1 (dvd_add ((pow_dvd hx).2 (le_refl _)) ((pow_dvd hy).2 hlt.le))

theorem v_add_pos_of_zero {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h1 : v x = 0) (h2 : v y = 0) :
    0 < v (x+y) := by
  have hh1 : ¬ 2 ∣ x := by simpa [h1] using (mt (pow_dvd (k:=1) hx).1 (by omega))
  have hh2 : ¬ 2 ∣ y := by simpa [h2] using (mt (pow_dvd (k:=1) hy).1 (by omega))
  apply (pow_dvd (k:=1) (show 0 < x+y by omega)).1
  simp only [pow_one]
  omega

def band (M d : ℕ) := if d=0 then 0 else if 2*Nat.log 2 M < d then 1 else 2+Nat.log 2 d

theorem low_separates {M u w : ℕ} (hu : u ≤ Nat.log 2 M) (hw : 2*u < w) :
    band M u ≠ band M w := by
  by_cases h0 : u = 0
  · simp [band,h0,show w ≠ 0 by omega]
    split <;> omega
  have hf : ¬ 2*Nat.log 2 M < u := by omega
  have hlog := Nat.log_mono_right (b := 2) (show u*2 ≤ w by omega)
  rw [Nat.log_mul_base (by decide) h0] at hlog
  simp only [band, if_neg h0, if_neg hf, if_neg (show w ≠ 0 by omega)]
  split <;> omega

theorem same_band {x y M : ℕ} (hx : 0 < x) (hy : 0 < y) (hyM : y ≤ M)
    (he : band M (v (x+y)) = band M (v (x*y))) :
    v x = v y ∧ 0 < v y ∧ v (x*y) ≤ 2*Nat.log 2 M ∧
      band M (v (x*y)) = 2 + Nat.log 2 (2*v y) := by
  have hbound := (v_le_log hy).trans (Nat.log_mono_right hyM)
  rw [v_mul hx hy] at he ⊢
  rcases lt_trichotomy (v x) (v y) with h | h | h
  · rw [v_add_of_lt hx hy h] at he
    exact (low_separates (h.le.trans hbound) (by omega) he).elim
  · have hpos : 0 < v y := by
      by_contra! hzero
      have h0 : v y = 0 := by omega
      have hs := v_add_pos_of_zero hx hy (h.trans h0) h0
      simp [h,h0,band,Nat.ne_of_gt hs] at he
      split at he <;> omega
    have hsmall : v x + v y ≤ 2*Nat.log 2 M := by omega
    refine ⟨h,hpos,hsmall,?_⟩
    rw [band, if_neg (by omega), if_neg (by omega), show v x + v y = 2*v y by omega]
  · rw [Nat.add_comm x y, v_add_of_lt hy hx h] at he
    exact (low_separates hbound (by omega) he).elim

theorem band_bound (M d : ℕ) : band M d < 3+Nat.log 2 (2*Nat.log 2 M) := by
  unfold band
  split
  · omega
  split
  · omega
  next h => have := Nat.log_mono_right (b := 2) (Nat.le_of_not_gt h); omega

#print axioms same_band
#print axioms band_bound
end Green22ValuationBands
