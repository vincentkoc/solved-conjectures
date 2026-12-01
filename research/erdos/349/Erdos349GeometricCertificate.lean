import Erdos349FinitePrefixIntervals

/-! For a rounded geometric ray with base strictly between one and two, the
prefix interval test is both sufficient and necessary. -/

open Filter Finset

namespace Erdos349Prefix

noncomputable def term (t r : ℝ) (i : ℕ) : ℤ := ⌊t * r ^ i⌋

/-- Two explicit margins suffice to keep all subsequent weights fresh and below twice their predecessor. -/
def margin (t r : ℝ) (i : ℕ) (b : ℝ) : Prop :=
  b ≤ (r - 1) * (t * r ^ i) ∧ b ≤ (2 - r) * (t * r ^ i)

theorem margin_mono {t r b : ℝ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2)
    {i j : ℕ} (hij : i ≤ j) (h : margin t r i b) : margin t r j b := by
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hij) ht.le
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hpow (by linarith)),
    h.2.trans (mul_le_mul_of_nonneg_left hpow (by linarith))⟩

theorem eventually_margin {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2) (b : ℝ) :
    ∀ᶠ i : ℕ in atTop, margin t r i b := by
  have x : Tendsto (fun i : ℕ => t * r ^ i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop ht
  exact ((x.const_mul_atTop (show 0 < r - 1 by linarith)).eventually_ge_atTop b).and
    ((x.const_mul_atTop (show 0 < 2 - r by linarith)).eventually_ge_atTop b)

theorem term_tends {t r : ℝ} (ht : 0 < t) (hr : 1 < r) :
    Tendsto (term t r) atTop atTop :=
  tendsto_floor_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop ht)

theorem term_mono {t r : ℝ} (ht : 0 < t) (hr : 1 < r) : Monotone (term t r) :=
  fun _ _ h => Int.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le h) ht.le)

theorem term_nonneg {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (n : ℕ) : 0 ≤ term t r n :=
  Int.floor_nonneg.mpr (mul_nonneg ht.le (pow_nonneg (by linarith) _))

theorem term_bounds {t r : ℝ} {i : ℕ} {L : ℤ} (h : margin t r i ((L : ℝ) + 2)) :
    L + term t r i ≤ term t r (i+1) ∧ L + term t r (i+1) ≤ 2 * term t r i := by
  let x := t * r ^ i
  have e : t * r ^ (i + 1) = r * x := by dsimp [x]; rw [pow_succ]; ring
  obtain ⟨hg, hs⟩ := h
  change (L : ℝ) + 2 ≤ (r - 1) * x at hg
  change (L : ℝ) + 2 ≤ (2 - r) * x at hs
  simp only [term, e]
  change L + ⌊x⌋ ≤ ⌊r * x⌋ ∧ L + ⌊r * x⌋ ≤ 2 * ⌊x⌋
  constructor
  · exact_mod_cast (show (L : ℝ) + ⌊x⌋ ≤ (⌊r*x⌋ : ℝ) by
      nlinarith [Int.floor_le x, Int.lt_floor_add_one (r*x)])
  · exact_mod_cast (show (L : ℝ) + ⌊r*x⌋ ≤ 2 * (⌊x⌋ : ℝ) by
      nlinarith [Int.floor_le (r*x), Int.lt_floor_add_one x])

variable {ι : Type*} [DecidableEq ι]

/-- At a fixed index only the first j+2 weights and finitely many starting points are tested. -/
def certified (f : ℕ → ι) (w : ι → ℤ) (t r : ℝ) : Prop :=
  ∃ j : ℕ, margin t r j 3 ∧ ∃ T ∈ sums f w (j+1), window f w (j+1) T (w (f (j+1)))

theorem complete_iff_certified {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2)
    (f : ℕ → ι) (w : ι → ℤ) (he : ∀ i, w (f i) = term t r i) :
    complete f w ↔ certified f w t r := by
  have heq : w ∘ f = term t r := funext he
  have hmono : Monotone (w ∘ f) := heq ▸ term_mono ht hr
  have hpos : ∀ i, 0 ≤ w (f i) := fun i => he i ▸ term_nonneg ht hr i
  have htend : Tendsto (w ∘ f) atTop atTop := heq ▸ term_tends ht hr
  have inc {i : ℕ} (h : margin t r i 3) : w (f i) < w (f (i+1)) := by
    have hb := (term_bounds (t := t) (r := r) (i := i) (L := 1) (by norm_num; exact h)).1
    rw [he, he]
    omega
  constructor
  · intro hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp hc
    let L := max T 1
    obtain ⟨n, hn⟩ := (eventually_margin ht hr h2 ((L : ℝ) + 2)).exists
    have htL : T ≤ L := le_max_left ..
    have h1L : 1 ≤ L := le_max_right ..
    have hm (i : ℕ) (hi : n ≤ i) : margin t r i ((L : ℝ) + 2) := margin_mono ht hr h2 hi hn
    have hb (i : ℕ) (hi : n ≤ i) : margin t r i 3 := by
      have h := hm i hi
      have : (1 : ℝ) ≤ L := by exact_mod_cast h1L
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hf := fresh_of_gap hmono (inc (hb n le_rfl))
    obtain ⟨hg, hs⟩ := term_bounds (hm (n+1) (by omega))
    simp only [← he] at hg hs
    have hw := forced_window hmono hpos hT hf (by linarith) (by linarith)
    refine ⟨n + 1, hb _ (by omega), T, hw (mem_Ico.mpr ⟨le_rfl, ?_⟩), hw⟩
    linarith [hpos (n + 1), inc (hb (n+1) (by omega))]
  · rintro ⟨j, hj, T, _, hw⟩
    have hm (i : ℕ) (hi : j ≤ i) := margin_mono ht hr h2 hi hj
    apply bootstrap hw _ _ htend
    · rintro (_|i) hi
      · omega
      · exact fresh_of_gap hmono (inc (hm i (by omega)))
    · intro i hi
      have hb := (term_bounds (t := t) (r := r) (i := i) (L := 1) (by norm_num; exact hm i (by omega))).2
      rw [he, he]
      omega

end Erdos349Prefix

#print axioms Erdos349Prefix.complete_iff_certified
