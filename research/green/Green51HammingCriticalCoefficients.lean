import Green51HammingCylinderDensity

/-! # Necessary codimensions at the half-density scale -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51HammingCapacity

/-- The whole interval below a strictly supercritical witness density has the same upper bound. -/
theorem upper_interval (n d : ℕ) (hd : 2 ≤ d) (fits : d < n) :
    ∃ β : ℝ, 1 / 2 - ((d:ℝ) / Real.sqrt (2 * Real.pi)) / Real.sqrt n < β ∧ β ≤ 1 / 2 ∧
      ∀ α ≤ β, Green51.guaranteedMaxCosetDim n α ≤ n - d - 1 := by
  let r := (n - d - 1) / 2
  let m := 2 * r + d + 1
  have lo : m ≤ n := by dsimp [m, r]; omega
  have hi : n ≤ m + 1 := by dsimp [m, r]; omega
  refine ⟨1 / 2 - (d:ℝ) * central (m + 1), ?_, ?_, fun α cut => two_ranks rfl lo hi hd cut⟩
  · apply sub_lt_sub_left
    have sqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have np : 0 ≤ central (m + 1) := by unfold central; positivity
    have a := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hi : (n:ℝ)≤(m + 1:ℕ))) np).trans_lt
      (central_sqrt (m + 1))
    have b : central (m + 1) < (1 / Real.sqrt (2 * Real.pi)) / Real.sqrt n :=
      (lt_div_iff₀ sqrtpos).mpr (by simpa only [mul_comm] using a)
    calc
      (d:ℝ) * central (m + 1) < d * ((1 / Real.sqrt (2 * Real.pi)) / Real.sqrt n) :=
        mul_lt_mul_of_pos_left b (by exact_mod_cast (by omega : 0 < d))
      _ = _ := by ring
  · exact sub_le_self _ (by unfold central; positivity)

/-- A pointwise upper bound at every critical coefficient with `2 ≤ d < n`. -/
theorem critical_upper (n d : ℕ) (hd : 2 ≤ d) (fits : d < n) {α : ℝ}
    (density : α ≤ 1 / 2 - ((d:ℝ) / Real.sqrt (2 * Real.pi)) / Real.sqrt n) :
    Green51.guaranteedMaxCosetDim n α ≤ n - d - 1 := by
  obtain ⟨β, high, _, bound⟩ := upper_interval n d hd fits
  exact bound α (density.trans high.le)
/-- Every admissible codimension in the literal one-half quantifiers grows at least linearly with the coefficient. -/
theorem necessary_codimension {c : ℝ} (pos : 0 < c) {b : ℕ}
    (law : ∀ᶠ n : ℕ in Filter.atTop, ∀ α : ℝ, α>1 / 2 - c / Real.sqrt n → α≤1 →
      n ≤ Green51.guaranteedMaxCosetDim n α + b) :
    ⌊c * Real.sqrt (2 * Real.pi)⌋₊+1 ≤ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp law
  let d := ⌊c * Real.sqrt (2 * Real.pi)⌋₊
  let n := 2 * N + d + 1
  let α := 1 / 2 - (d:ℝ) * central n
  have nd : N ≤ n := by dsimp [n]; omega
  have nn : 0 < n := by dsimp [n]; omega
  have root : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast nn)
  have spi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have to_c : (d:ℝ) / Real.sqrt (2 * Real.pi) ≤ c :=
    (div_le_iff₀ spi).mpr (Nat.floor_le (by positivity))
  have hi : (d:ℝ) * central n < c / Real.sqrt n := by
    by_cases dz : d=0
    · simp only [dz, Nat.cast_zero, zero_mul]
      positivity
    · apply (lt_div_iff₀ root).mpr
      calc
        _ = (d:ℝ) * (Real.sqrt n * central n) := by ring
        _ < d * (1 / Real.sqrt (2 * Real.pi)) := by
          apply mul_lt_mul_of_pos_left (central_sqrt n)
          exact_mod_cast (by omega : 0 < d)
        _ = (d:ℝ) / Real.sqrt (2 * Real.pi) := by ring
        _ ≤ c := to_c
  have non : 0 ≤ (d:ℝ) * central n := by unfold central; positivity
  have lower := hN n nd α (by dsimp [α]; linarith only [hi]) (by dsimp [α]; linarith only [non])
  have size : α ≤ ((Green50Sharp.ball n N).dens:ℝ) := ball_mass_unshifted (d:=d) (r:=N) rfl
  have upper := guarantee_of_witness _ size
  rw [Green51TopLayers.doubled_dimension] at upper
  change d + 1 ≤ b
  dsimp only [n] at lower upper
  omega

end Green51HammingCapacity

#print axioms Green51HammingCapacity.upper_interval
#print axioms Green51HammingCapacity.critical_upper
#print axioms Green51HammingCapacity.necessary_codimension
