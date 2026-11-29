import Green40CodeBasisThreshold

/-! # Density of optimal binary radius-two codes at each length -/

open Green40 Green40CodeBasisThreshold Green40RadiusTwoBall Green33BinaryDirections
open scoped ENNReal

namespace Green40PlateauDensity

noncomputable def ratio (N d : ℕ) : ℝ≥0∞ :=
  (Nat.card (hammingBall N 2) : ℝ≥0∞)/(2:ℝ≥0∞)^d

private lemma quotient_order {N : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N)) :
    Nat.card (𝔽₂ N ⧸ V) = 2^(Module.finrank (ZMod 2) (𝔽₂ N ⧸ V)) := by
  classical
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]

private lemma code_ratio {N d : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N))
    (ord : Nat.card (𝔽₂ N ⧸ V)=2^d) :
    (Nat.card V : ℝ≥0∞)*(Nat.card (hammingBall N 2) : ℝ≥0∞)/(2:ℝ≥0∞)^N=ratio N d := by
  have sz := Submodule.card_eq_card_quotient_mul_card V
  rw [ord,show Nat.card (𝔽₂ N)=2^N by rw [Nat.card_eq_fintype_card,cube_card]] at sz
  have h : (2:ℝ≥0∞)^N=Nat.card V*(2:ℝ≥0∞)^d := by exact_mod_cast sz
  have hv : (Nat.card V : ℝ≥0∞)≠0 := by exact_mod_cast (Nat.card_pos (α:=V)).ne'
  rw [ratio,h,ENNReal.mul_div_mul_left _ _ hv (by simp)]

/-- A feasible redundancy supplies an upper bound at the given length. -/
theorem density_le {N d : ℕ} (h : basisSize d ≤ N+1) : minDensity N 2 ≤ ratio N d := by
  obtain ⟨V,cov,ord⟩ := (feasible_iff ..).mpr h
  apply iInf_le_of_le V
  exact iInf_le_of_le cov (code_ratio V ord).le

/-- Excluding the next redundancy bounds every covering code from below. -/
theorem density_ge {N d : ℕ} (h : N+1 < basisSize (d+1)) : ratio N d ≤ minDensity N 2 := by
  apply le_iInf
  intro V
  apply le_iInf
  intro cov
  let e:=Module.finrank (ZMod 2) (𝔽₂ N ⧸ V)
  have he : Feasible N e := ⟨V,cov,quotient_order V⟩
  have bound : e ≤ d := by
    by_contra! hg
    exact (not_le.mpr h) ((basisSize_mono hg).trans ((feasible_iff ..).mp he))
  rw [code_ratio V (quotient_order V)]
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ≥0∞)) bound) _

/-- Exact minimum density on every interval between consecutive threshold lengths. -/
theorem plateau {N d : ℕ} (lo : basisSize d≤N+1) (hi : N+1<basisSize (d+1)) :
    minDensity N 2=ratio N d := le_antisymm (density_le lo) (density_ge hi)

#print axioms density_le
#print axioms density_ge
#print axioms plateau
end Green40PlateauDensity
