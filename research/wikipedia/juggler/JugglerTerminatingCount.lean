import JugglerCutoffScales

/-! Power lower bound for starts that reach one within a logarithmic-in-logarithm horizon. -/

set_option pp.fullNames true

namespace JugglerConjecture.EvenPreimages

noncomputable def terminating (X T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun n => ∃ j ≤ T, jugglerStep^[j] n = 1)

theorem count_from_seed {X m k T : ℕ} (hm : 0 < m) (hx : (m + 1) ^ 2 ^ k ≤ X)
    (hs : ∃ t ≤ T, jugglerStep^[t] m = 1) :
    m ^ (2 ^ k - 1) ≤ (terminating X (k + T)).card := by
  classical
  obtain ⟨t, ht, done⟩ := hs
  apply (card_cohort m k).trans
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hl, hu, _⟩ := cohort_spec hn
  have hp : 0 < m ^ 2 ^ k := pow_pos hm _
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hu.trans_le hx).le⟩,
    k + t, Nat.add_le_add_left ht _, cohort_hits_one done hn⟩

set_option exponentiation.threshold 2050 in
theorem count_at_cutoff
    (seed : ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ t ≤ 100, jugglerStep^[t] n = 1)
    {X : ℕ} (hX : 1000 ≤ X) :
    X ^ 1999 ≤ (1000000 * (terminating X (Nat.log 2 (Nat.log 1000 X) + 101)).card) ^ 2000 := by
  obtain ⟨k, m, hk, he, lo, hi, inside, beyond⟩ := scale_at_cutoff hX
  have hm : 0 < m := by omega
  have hs₁ : 1 ≤ m.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ m by omega))
  have hs₂ : m.sqrt < 1001 := Nat.sqrt_lt'.mpr (by omega)
  obtain ⟨t, ht, done⟩ := seed m.sqrt hs₁ (by omega)
  have finish : ∃ t ≤ 101, jugglerStep^[t] m = 1 :=
    ⟨t + 1, by omega, by rw [Function.iterate_succ_apply, step_of_even he, done]⟩
  have count := count_from_seed hm inside finish
  have de : 2 ^ k - 1 + 1 = 2 ^ k := by
    have h : 0 < 2 ^ k := by positivity
    omega
  have absorb : m ^ 2 ^ k ≤ 1000000 * (terminating X (k + 101)).card := by
    calc
      _ = m * m ^ (2 ^ k - 1) := by rw [Nat.mul_comm, ← pow_succ, de]
      _ ≤ _ := Nat.mul_le_mul hi.le count
  rw [← hk]
  calc
    X ^ 1999 ≤ ((m + 3) ^ 2 ^ k) ^ 1999 := Nat.pow_le_pow_left beyond.le _
    _ = ((m + 3) ^ 1999) ^ 2 ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (m ^ 2000) ^ 2 ^ k := Nat.pow_le_pow_left (short_gap_power lo) _
    _ = (m ^ 2 ^ k) ^ 2000 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left absorb _

#print axioms JugglerConjecture.EvenPreimages.count_from_seed
#print axioms JugglerConjecture.EvenPreimages.count_at_cutoff

end JugglerConjecture.EvenPreimages
