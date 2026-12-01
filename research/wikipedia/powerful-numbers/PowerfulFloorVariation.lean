import PowerfulRoundedMass

/-! Sharp total-variation bounds for floor counts with a small omitted tail. -/

set_option pp.fullNames true
open Finset

namespace PowerfulNumbersDensity.SquarefreeLaw

noncomputable def probability (w : ℕ → ℝ) (E : Set ℕ) : ℝ :=
  mass w E / ∑' b, w b

noncomputable def distance (v w : ℕ → ℝ) : ℝ :=
  sSup (Set.range fun E : Set ℕ => |probability v E - probability w E|)

theorem probability_complement {w : ℕ → ℝ} (hw : Summable w) (hW : 0 < ∑' b, w b)
    (E : Set ℕ) : 1 - probability w E = probability w Eᶜ := by
  simp only [probability]
  field_simp
  linarith [mass_complement hw E]

theorem probability_mem {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    (hW : 0 < ∑' b, w b) (E : Set ℕ) :
    0 ≤ probability w E ∧ probability w E ≤ 1 := by
  have h := mass_nonneg h0 Eᶜ
  exact ⟨div_nonneg (mass_nonneg h0 E) hW.le,
    (div_le_one hW).2 (by linarith [mass_complement hw E])⟩

theorem rounded_fraction_le_one {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    (hW : 0 < ∑' b, w b) {s : ℝ} (hs : 0 < s) :
    (∑' b, rounded s w b) / (s * ∑' b, w b) ≤ 1 := by
  apply (div_le_one (mul_pos hs hW)).2
  simpa [mass] using mass_rounded_le hw h0 hs.le Set.univ

theorem fraction_mul_probability {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    (hW : 0 < ∑' b, w b) {s : ℝ} (hs : 0 < s) (hR : 0 < ∑' b, rounded s w b) (E : Set ℕ) :
    ((∑' b, rounded s w b) / (s * ∑' b, w b)) * probability (rounded s w) E ≤
      probability w E := by
  have h := mass_rounded_le hw h0 hs.le E
  unfold probability
  field_simp
  nlinarith [mul_pos hs hW, mul_nonneg (sub_nonneg.mpr h) hR.le]

theorem discrepancy_le_deficit {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    (hW : 0 < ∑' b, w b) {s : ℝ} (hs : 0 < s) (hR : 0 < ∑' b, rounded s w b) (E : Set ℕ) :
    |probability (rounded s w) E - probability w E| ≤
      1 - (∑' b, rounded s w b) / (s * ∑' b, w b) := by
  have hr := rounded_summable hw h0 hs.le
  have hm := probability_mem hr (fun b => Nat.cast_nonneg _) hR E
  apply event_discrepancy (rounded_fraction_le_one hw h0 hW hs) hm.1 hm.2
    (fraction_mul_probability hw h0 hW hs hR E)
  rw [probability_complement hr hR E, probability_complement hw hW E]
  exact fraction_mul_probability hw h0 hW hs hR Eᶜ

theorem sharp_bounds {w : ℕ → ℝ} (hw : Summable w) (h0 : ∀ b, 0 ≤ w b)
    (hW : 0 < ∑' b, w b) {s : ℝ} (hs : 0 < s) (hR : 0 < ∑' b, rounded s w b) (K : ℕ) :
    let q := (∑' b, rounded s w b) / (s * ∑' b, w b)
    let E := (↑(range K) : Set ℕ)
    (1-q) - ((1-q)*probability w Eᶜ/q + K/(s * ∑' b, w b)) ≤
      probability (rounded s w) E - probability w E ∧
    probability (rounded s w) E - probability w E ≤ distance (rounded s w) w ∧
    distance (rounded s w) w ≤ 1-q := by
  intro q E
  have hq : 0 < q := div_pos hR (mul_pos hs hW)
  have hq' : q ≤ 1 := rounded_fraction_le_one hw h0 hW hs
  have upper := discrepancy_le_deficit hw h0 hW hs hR
  have hb : BddAbove (Set.range fun F : Set ℕ =>
      |probability (rounded s w) F - probability w F|) :=
    ⟨1-q, by rintro _ ⟨F,rfl⟩; exact upper F⟩
  refine ⟨?_, (le_abs_self _).trans (le_csSup hb ⟨E,rfl⟩), ?_⟩
  · apply cutoff_witness hq hq'
    · rw [probability_complement (rounded_summable hw h0 hs.le) hR E,
        probability_complement hw hW E]
      exact fraction_mul_probability hw h0 hW hs hR Eᶜ
    · exact (probability_complement hw hW E).le
    · have h := initial_rounding_loss w s K
      change s * mass w E - mass (rounded s w) E ≤ K at h
      unfold probability
      dsimp [q]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hR.le]
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨F,rfl⟩
    exact upper F

#print axioms PowerfulNumbersDensity.SquarefreeLaw.discrepancy_le_deficit
#print axioms PowerfulNumbersDensity.SquarefreeLaw.sharp_bounds

end PowerfulNumbersDensity.SquarefreeLaw
