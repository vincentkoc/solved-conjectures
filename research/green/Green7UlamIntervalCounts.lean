import Green7CertifiedSeed
import Green7QuarterExcursionCheck
import Green7CertifiedWindowBound

/-! Uniform counts, including intervals which start before the last seed. -/

namespace Green7UlamIntervalCounts

open Green7WindowCertificate Green7SeedExcursions Green7CertifiedSeed Green7QuarterExcursionCheck
open Green7CertifiedWindowBound Erdos342

theorem seed_eq : seed = fun n ↦ decide (n∈values) := by
  funext n
  by_cases hn : n<115
  · exact value_table ⟨n,hn⟩
  · have small : ∀ v ∈ values, v < 115 := by decide +kernel
    have hmem : n ∉ values := fun h ↦ hn (small n h)
    have hb : (20856180116314614100906766789585246:ℕ) < 2^n :=
      lt_of_lt_of_le (by decide +kernel : (20856180116314614100906766789585246:ℕ) < 2^115)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [seed,Nat.testBit_eq_false_of_lt hb,hmem]

theorem late_bound {a : ℕ → ℕ} (ha : IsUlamSequence a) (w : ℕ → Bool)
    (hw : ∀ i, w i = true ↔ i ∈ Set.range a) {n : ℕ} (hn : 114 < n) (l : ℕ) :
    4*mass w n l ≤ l+15 := by
  have h := seed_legal ha n hn (shift w n) (fun i ↦ hw (n+i))
  rw [← seed_eq] at h
  simpa only [mass_shift,add_zero,one_mul] using window_bound excursions_checked h 0 l

theorem mass_congr_on {w v : ℕ → Bool} {n l : ℕ}
    (h : ∀ i, n ≤ i → i < n+l → w i = v i) : mass w n l = mass v n l := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    have h' : ∀ i, n+1 ≤ i → i < (n+1)+l → w i = v i := fun i hl hr ↦ h i (by omega) (by omega)
    simp only [mass, h n le_rfl (by omega), ih h']

theorem initial_table :
    (∀ n l : Fin 116, n.val+l.val ≤ 115 → 4*mass seed n l ≤ l.val+22) ∧
    (∀ n : Fin 116, 4*mass seed n (115-n.val) ≤ (115-n.val)+3) ∧
    mass seed 1 18=10 := by
  set_option maxHeartbeats 0 in decide +kernel

theorem early_mass {a : ℕ → ℕ} (ha : IsUlamSequence a) (w : ℕ → Bool)
    (hw : ∀ i, w i=true ↔ i∈Set.range a) {n l : ℕ} (hl : n+l≤115) :
    mass w n l=mass seed n l := by
  apply mass_congr_on
  intro i _ hi
  rw [seed_eq]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (hw i).trans (actual_values ha i (by omega)).symm

theorem every_interval {a : ℕ → ℕ} (ha : IsUlamSequence a) (w : ℕ → Bool)
    (hw : ∀ i, w i=true ↔ i∈Set.range a) (n l : ℕ) :
    4*mass w n l ≤ l+22 := by
  by_cases hl : n+l≤115
  · rw [early_mass ha w hw hl]
    exact initial_table.1 ⟨n,by omega⟩ ⟨l,by omega⟩ hl
  by_cases hn : 114 < n
  · have := late_bound ha w hw hn l
    omega
  let s := 115-n
  have eq : n+s=115 := by dsimp [s]; omega
  have t := initial_table.2.1 ⟨n,by omega⟩
  change 4*mass seed n s ≤ s+3 at t
  rw [← early_mass ha w hw eq.le] at t
  have late := late_bound ha w hw (n:=115) (by decide) (l-s)
  have sum := mass_add w n s (l-s)
  rw [eq,show s+(l-s)=l by dsimp [s]; omega] at sum
  omega

theorem sharp_intercept {a : ℕ → ℕ} (ha : IsUlamSequence a) (w : ℕ → Bool)
    (hw : ∀ i, w i=true ↔ i∈Set.range a) (B : ℕ) :
    (∀ n l : ℕ, 4*mass w n l ≤ l+B) ↔ 22 ≤ B := by
  constructor
  · intro h
    have t := h 1 18
    rw [early_mass ha w hw (by decide),initial_table.2.2] at t
    omega
  · intro hb n l
    have := every_interval ha w hw n l
    omega

end Green7UlamIntervalCounts
