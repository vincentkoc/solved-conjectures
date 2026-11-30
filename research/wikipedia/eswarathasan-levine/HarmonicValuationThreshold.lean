import HarmonicValuationPrefix

/-! # Harmonic valuation thresholds from the leading digits -/

namespace EswarathasanLevineConjecture.ValuationLevels

theorem positive_iff_mem {p n : ℕ} (hp : p.Prime) (hn : 0<n) :
    0<padicValRat p (harmonic n) ↔ n∈harmonicNumDivisibleSet p := by
  change 0<padicValRat p (harmonic n) ↔ 1≤n ∧ (p:ℤ) ∣ (harmonic n).num
  rw [padicValRat_def]
  by_cases h : (p:ℤ) ∣ (harmonic n).num
  · have den : ¬p ∣ (harmonic n).den := fun h' =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Int.ofNat_dvd_left.mp h) h' (harmonic n).reduced
    have nz : padicValInt p (harmonic n).num ≠ 0 := by
      rw [Ne, padicValInt.eq_zero_iff]
      simp [hp.ne_one, (Rat.num_ne_zero.mpr (harmonic_pos hn.ne').ne'), h]
    rw [padicValNat.eq_zero_of_not_dvd den]
    simpa [h, Nat.pos_of_ne_zero nz] using (show 1≤n from hn)
  · rw [padicValInt.eq_zero_of_not_dvd h]
    simp [h]

theorem prefix_threshold {p : ℕ} (hp : p.Prime) (n j : ℕ) (hn : 0<n/p^j) :
    1-(j:ℤ) ≤ padicValRat p (harmonic n) ↔ n/p^j ∈ harmonicNumDivisibleSet p := by
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one, Nat.cast_zero, sub_zero] at *
    rw [←positive_iff_mem hp hn]
    omega
  | succ j ih =>
    have eq : n/p^(j+1)=(n/p)/p^j := by rw [pow_succ',Nat.div_div_eq_div_mul]
    rw [eq] at hn ⊢
    have hn' : n/p≠0 := by rintro h; simp [h] at hn
    rw [←ih (n/p) hn]
    by_cases h : padicValRat p (harmonic (n/p))≤0
    · rw [prefix_drop hp hn' h]
      push_cast
      omega
    · have hi := integral_child hp hn' (lt_of_not_ge h)
      push_cast
      omega

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.positive_iff_mem
#print axioms EswarathasanLevineConjecture.ValuationLevels.prefix_threshold
