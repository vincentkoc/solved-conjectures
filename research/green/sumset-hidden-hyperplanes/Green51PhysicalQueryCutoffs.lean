import Green51HiddenPlaneSeparation
import Green51QueryThresholds
import Green51FlatMultiplicityLaw

/-! # Comparison of sampling distance with the actual hyperplane count -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Real Green53BasisHoles Green51FlatMultiplicityLaw Green51OmissionHyperplaneWindow

theorem logarithmic_bounds {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) {δ : ℝ} (hp : 0<δ) (hl : δ<1) :
    ((h:ℝ)*log 2+log (1+1/δ^2)< log (1+(contained 1 A:ℝ)) → 0< contained 1 A ∧ distance h A≤δ) ∧
    ((0< contained 1 A ∧ distance h A≤δ) → (h:ℝ)*log 2+log (1-δ)< log (1+(contained 1 A:ℝ))) := by
  have power : 1≤(2:ℝ)^h := one_le_pow₀ (by norm_num)
  have lg : log ((2:ℝ)^h)=(h:ℝ)*log 2 := log_pow _ _
  constructor
  · intro hi
    rw [←lg] at hi
    have g := large_count power (Nat.cast_nonneg (contained 1 A)) hp (v:=distance h A)
      (fun hz => (physical_bounds h A (by exact_mod_cast hz)).2) hi
    exact ⟨by exact_mod_cast g.1,g.2⟩
  · rintro ⟨hz,tv⟩
    rw [←lg]
    exact small_distance (by positivity) (Nat.cast_nonneg _) hl (physical_bounds h A hz).1 tv

noncomputable def closeMass (n h : ℕ) (p δ : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  0< contained 1 A ∧ distance h A≤δ)

theorem query_sandwich (n h : ℕ) (p : Set.Icc (0:ℝ) 1) {δ : ℝ} (hp : 0<δ) (hl : δ<1) :
    tail n 1 p ((h:ℝ)*log 2+log (1+1/δ^2))≤ closeMass n h p δ ∧
    closeMass n h p δ≤ tail n 1 p ((h:ℝ)*log 2+log (1-δ)) :=
  ⟨prob_mono p.2.1 p.2.2 _ (fun A _ => (logarithmic_bounds h A hp hl).1),
   prob_mono p.2.1 p.2.2 _ (fun A _ => (logarithmic_bounds h A hp hl).2)⟩

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.logarithmic_bounds
#print axioms Green51HiddenFlatSampling.query_sandwich
