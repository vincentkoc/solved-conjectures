import Green23ObstructedPrimePart
import Green23PositiveLegPairs
import FormalConjectures.GreensOpenProblems.«23»

/-! Exact gcd spectrum of pairs whose legs have the same residue modulo a positive period. -/

namespace Green23LeastPeriodGcd

open Green23PositiveLegPairs Green23ObstructedPrimePart

theorem arbitrarily_large {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    badPart m ∣ d ↔ ∀ B : ℕ, ∃ x y, B < x ∧ B < y ∧ Witness m d x y := by
  constructor
  · intro hb B
    have hq := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m d)) (Nat.gcd_pos_of_pos_left d hm)
    obtain ⟨x, y, hx, hy, hw⟩ := primitive_large hq ((badPart_dvd_iff hm hd).mp hb) B
    exact ⟨d*x, d*y, hx.trans_le (Nat.le_mul_of_pos_left x hd),
      hy.trans_le (Nat.le_mul_of_pos_left y hd), scale_witness hd hw⟩
  · intro h
    obtain ⟨x, y, _, _, hw⟩ := h 0
    exact (badPart_dvd_iff hm hd).mpr (admissible_of_witness hm hw)

theorem gcd_spectrum {m d : ℕ} (hm : 0 < m) :
    (∃ x y, Witness m d x y) ↔ 0 < d ∧ badPart m ∣ d := by
  constructor
  · rintro ⟨x, y, hw⟩
    have hd : 0 < d := hw.2.2.2.1 ▸ Nat.gcd_pos_of_pos_left y hw.1
    exact ⟨hd, (badPart_dvd_iff hm hd).mpr (admissible_of_witness hm hw)⟩
  · rintro ⟨hd, hb⟩
    obtain ⟨x, y, _, _, hw⟩ := (arbitrarily_large hm hd).mp hb 0
    exact ⟨x, y, hw⟩

theorem least_gcd {m : ℕ} (hm : 0 < m) :
    IsLeast {d : ℕ | ∃ x y, Witness m d x y} (badPart m) := by
  refine ⟨(gcd_spectrum hm).mpr ⟨badPart_positive hm, dvd_refl _⟩, ?_⟩
  intro d hd
  obtain ⟨hp, hv⟩ := (gcd_spectrum hm).mp hd
  exact Nat.le_of_dvd hp hv

def residueColor {m : ℕ} (hm : 0 < m) (x : ℕ) : Fin m := ⟨x % m, Nat.mod_lt _ hm⟩

theorem residueColor_eq {m x y : ℕ} (hm : 0 < m) :
    residueColor hm x = residueColor hm y ↔ x ≡ y [MOD m] := Fin.ext_iff

theorem periodic_coloring {m k : ℕ} (hm : 0 < m) (c : ℕ → Fin k)
    (hc : ∀ x y, x ≡ y [MOD m] → c x = c y) {d : ℕ} (hd : 0 < d) (h : badPart m ∣ d)
    (B : ℕ) : ∃ x y : ℕ, B < x ∧ B < y ∧ c x = c y ∧ x.gcd y = d ∧ IsSquare (x^2+y^2) := by
  obtain ⟨x, y, hx, hy, _, _, hr, hg, hs⟩ := (arbitrarily_large hm hd).mp h B
  exact ⟨x, y, hx, hy, hc x y hr, hg, hs⟩

theorem periodic_green_23 {m k : ℕ} (hm : 0 < m) (c : ℕ → Fin k)
    (hc : ∀ x y, x ≡ y [MOD m] → c x = c y) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2+y^2) := by
  obtain ⟨x, y, hx, hy, hxy, _, hs⟩ := periodic_coloring hm c hc (badPart_positive hm) (dvd_refl _) 0
  exact ⟨x, y, hx, hy, hxy, hs⟩

end Green23LeastPeriodGcd
