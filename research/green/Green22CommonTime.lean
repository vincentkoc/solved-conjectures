import Green22DirichletShifts

/-! # A quantitative common time for a finite set of logarithmic shifts -/

open Green22IntegerLogSpacing Green22DirichletMeanSquare Green22DivisorOverlap Green22DirichletShifts

namespace Green22CommonTime

noncomputable def energy (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℝ := ‖polynomial S c t‖^2

noncomputable def cost (S : Finset ℕ) (c : ℕ → ℂ) (y : ℕ) (t : ℝ) : ℝ :=
  ‖multiplier c y t - 1‖^2 * energy S c t

theorem continuous_energy (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (energy S c) :=
  (continuous_polynomial S c).norm.pow 2

theorem continuous_cost (S : Finset ℕ) (c : ℕ → ℂ) (y : ℕ) : Continuous (cost S c y) :=
  (((continuous_const.mul (continuous_phase _)).sub continuous_const).norm.pow 2).mul
    (continuous_energy S c)

theorem integral_cost {S U : Finset ℕ} {R y : ℕ} (h : U ⊆ S) (hy : 0 < y)
    (hk : U.map (scale y hy) ⊆ S) (hs : ∀ n ∈ S, 0 < n ∧ n ≤ R) (c : ℕ → ℂ)
    (hc : ∀ n, 0 < n → ‖c n‖ = 1) (hm : ∀ n ∈ U, c (y*n) = c y * c n) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, cost S c y t) ≤
      4*T*((S.card:ℝ)-U.card) + 8*R*((S.card:ℝ)-U.card)^2 := by
  let V := U.map (scale y hy)
  have bound (A : Finset ℕ) (ha : A ⊆ S) (he : A.card = U.card) :
      (∫ t in (0:ℝ)..T, energy (S \ A) c t) ≤
        T*((S.card:ℝ)-U.card) + 2*R*((S.card:ℝ)-U.card)^2 := by
    have hsub := Finset.sdiff_subset (s := S) (t := A)
    have hcard : ((S \ A).card : ℝ) + U.card = S.card := by
      exact_mod_cast he ▸ Finset.card_sdiff_add_card_eq_card ha
    have hh := (abs_le.mp (energy_error (S \ A) c (fun n hn => hs n (hsub hn))
      (fun n hn => hc n (hs n (hsub hn)).1) T)).2
    change (∫ t in (0:ℝ)..T, energy (S \ A) c t) - _ ≤ _ at hh
    rw [show ((S \ A).card : ℝ) = (S.card : ℝ)-U.card by linarith] at hh
    linarith
  have hu := bound U h rfl
  have hv := bound V hk (Finset.card_map _)
  have hcont (A : Finset ℕ) : Continuous (fun t => 2 * energy (S \ A) c t) :=
    continuous_const.mul (continuous_energy _ _)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT ((continuous_cost S c y).intervalIntegrable _ _)
    (((hcont U).add (hcont V)).intervalIntegrable _ _) (fun t _ =>
      shift_cost h c hy hk (fun n hn => (hs n (h hn)).1) hm (hc y hy) t)
  change (∫ t in (0:ℝ)..T, cost S c y t) ≤
    ∫ t in (0:ℝ)..T, 2 * energy (S \ U) c t + 2 * energy (S \ V) c t at hi
  rw [intervalIntegral.integral_add ((hcont U).intervalIntegrable _ _) ((hcont V).intervalIntegrable _ _)] at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  linarith

theorem common_time {T : ℝ} (hT : 0 ≤ T) (Y S : Finset ℕ) (c : ℕ → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (∑ y ∈ Y, ∫ t in (0:ℝ)..T, cost S c y t) <
      ε^2 * ∫ t in (0:ℝ)..T, energy S c t) :
    ∃ t ∈ Set.Icc 0 T, ∀ y ∈ Y, ‖multiplier c y t - 1‖ < ε := by
  by_contra! hbad
  have hleft : Continuous (fun t => ε^2 * energy S c t) := continuous_const.mul (continuous_energy _ _)
  have hright : Continuous (fun t => ∑ y ∈ Y, cost S c y t) :=
    continuous_finsetSum _ (fun y _ => continuous_cost _ _ y)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
    (fun t ht => by
      obtain ⟨y,hy,hlarge⟩ := hbad t ht
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hlarge 2)
        (sq_nonneg (‖polynomial S c t‖))
      exact hh.trans (Finset.single_le_sum (f := fun a => cost S c a t)
        (fun a _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hy))
  change (∫ t in (0:ℝ)..T, ε^2 * energy S c t) ≤ ∫ t in (0:ℝ)..T, ∑ y ∈ Y, cost S c y t at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun y _ => (continuous_cost S c y).intervalIntegrable _ _)] at h
  exact hgap.not_ge h

#print axioms integral_cost
#print axioms common_time
end Green22CommonTime
