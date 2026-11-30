import Green51SumsetDimensionProducts
import Mathlib.Analysis.Subadditive

/-! # Fekete's lemma at exponential density thresholds -/

open scoped Pointwise

open Set Filter Topology
namespace Green51ExponentialDensityRate

noncomputable def weight (h : ℝ) (n : ℕ) := Real.exp (-h*n)

theorem weight_pos (h : ℝ) (n : ℕ) : 0<weight h n := Real.exp_pos _
theorem weight_le_one {h : ℝ} (pos : 0≤h) (n : ℕ) : weight h n≤1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos) (Nat.cast_nonneg n))

theorem weight_add (h : ℝ) (m n : ℕ) : weight h (m+n)=weight h m*weight h n := by
  simp [weight,Nat.cast_add,mul_add,Real.exp_add]

theorem subadditive_dimensions {h : ℝ} (pos : 0≤h) :
    Subadditive (fun n : ℕ => (Green51.guaranteedMaxCosetDim n (weight h n):ℝ)) := by
  intro m n
  dsimp only
  rw [weight_add]
  exact_mod_cast product_bound (m:=m) (n:=n) (weight_pos h m).le (weight_pos h n).le (weight_le_one pos m) (weight_le_one pos n)

noncomputable def normalized_dimension (h : ℝ) (n : ℕ) :=
  (Green51.guaranteedMaxCosetDim n (weight h n):ℝ)/n

noncomputable def dimension_rate (h : ℝ) := sInf (normalized_dimension h '' Set.Ici 1)

theorem rate_limit {h : ℝ} (pos : 0≤h) : Tendsto (normalized_dimension h) atTop (𝓝 (dimension_rate h)) := by
  have bound : BddBelow (range (normalized_dimension h)) := ⟨0,by rintro _ ⟨n,rfl⟩;unfold normalized_dimension;positivity⟩
  have result := (subadditive_dimensions pos).tendsto_lim bound
  rw [Subadditive.lim] at result
  exact result

theorem rate_le_block {h : ℝ} (pos : 0≤h) {n : ℕ} (hn : n≠0) : dimension_rate h≤normalized_dimension h n := by
  have bound : BddBelow (range (normalized_dimension h)) := ⟨0,by rintro _ ⟨j,rfl⟩;unfold normalized_dimension;positivity⟩
  have result := (subadditive_dimensions pos).lim_le_div bound hn
  rw [Subadditive.lim] at result
  exact result

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.weight
#print axioms Green51ExponentialDensityRate.weight_pos
#print axioms Green51ExponentialDensityRate.weight_le_one
#print axioms Green51ExponentialDensityRate.weight_add
#print axioms Green51ExponentialDensityRate.subadditive_dimensions
#print axioms Green51ExponentialDensityRate.normalized_dimension
#print axioms Green51ExponentialDensityRate.dimension_rate
#print axioms Green51ExponentialDensityRate.rate_limit
#print axioms Green51ExponentialDensityRate.rate_le_block
