import Green85IntervalRectangleCap

/-! # Optimizing the two slice inequalities at each density -/

namespace Green85IntervalOptimalCap

open Set MeasureTheory Real Green85IntervalOverlap Green85IntervalRectangleCap
open scoped ENNReal

noncomputable def radius (α : ℝ) := 1 - sqrt (1-α)

theorem radius_properties {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    0 < radius α ∧ radius α ≤ 1 ∧ α = 2*radius α-(radius α)^2 := by
  have pos := sqrt_nonneg (1-α)
  have sq := sq_sqrt (by linarith : 0 ≤ 1-α)
  dsimp [radius]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem optimized {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox)
    (fibres : ∀ x, (vertical A x).OrdConnected) {r R : ℝ} (rp : 0 < r) (rt : r ≤ 1)
    (mass : (volume A).toReal = 2*r-r^2) (rpos : 0 ≤ R) (cap : areaCap A R) :
    r^2 ≤ R := by
  by_cases e : r=1
  · subst r
    norm_num at mass ⊢
    by_contra! h
    let t := (1+R)/2
    have tp : 0 < t := by dsimp [t]; linarith
    have tl : t < 1 := by dsimp [t]; linarith
    have bound := area_bound hA hs fibres rpos cap tp tl.le
    rw [mass] at bound
    have order := (mul_le_mul_iff_left₀ (sub_pos.mpr tl)).mp bound
    dsimp [t] at order
    linarith
  · have bound := area_bound hA hs fibres rpos cap rp rt
    rw [mass] at bound
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr (lt_of_le_of_ne rt e))).mp
    linarith

theorem box_mass {A : Set (ℝ × ℝ)} (hs : A ⊆ unitBox) : (volume A).toReal ≤ 1 := by
  have bound := measure_mono (μ := volume) hs
  have one : volume unitBox = 1 := by
    rw [unitBox,Measure.volume_eq_prod,Measure.prod_prod]
    norm_num [Real.volume_Icc]
  rw [one] at bound
  simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) bound

theorem below_supremum {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox) (ne : A.Nonempty)
    (fibres : ∀ x, (vertical A x).OrdConnected) {s : ℝ} (sp : 0 ≤ s)
    (gap : s < (radius (volume A).toReal)^2) :
    ∃ u v y z : ℝ, corners A u v y z ∧ s < |u-v| * |y-z| := by
  have ap : 0 < (volume A).toReal :=
    ENNReal.toReal_pos (hA.measure_pos volume ne).ne' (volume_finite hs)
  obtain ⟨rp,rt,mass⟩ := radius_properties ap (box_mass hs)
  by_contra! h
  exact gap.not_ge (optimized hA hs fibres rp rt mass sp h)

theorem quarter {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox) (ne : A.Nonempty)
    (fibres : ∀ x, (vertical A x).OrdConnected) :
    ∃ u v y z : ℝ, corners A u v y z ∧ (volume A).toReal^2 / 4 < |u-v| * |y-z| := by
  have ap : 0 < (volume A).toReal :=
    ENNReal.toReal_pos (hA.measure_pos volume ne).ne' (volume_finite hs)
  obtain ⟨rp,rt,mass⟩ := radius_properties ap (box_mass hs)
  apply below_supremum hA hs ne fibres (by positivity)
  have strict : (volume A).toReal/2 < radius (volume A).toReal := by nlinarith [sq_pos_of_pos rp]
  nlinarith [mul_pos (sub_pos.mpr strict) (add_pos rp (half_pos ap))]

end Green85IntervalOptimalCap

#print axioms Green85IntervalOptimalCap.radius
#print axioms Green85IntervalOptimalCap.radius_properties
#print axioms Green85IntervalOptimalCap.optimized
#print axioms Green85IntervalOptimalCap.box_mass
#print axioms Green85IntervalOptimalCap.below_supremum
#print axioms Green85IntervalOptimalCap.quarter
