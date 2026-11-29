import Green51DownwardDoubleGeometry
import Green51KleitmanDiameter

/-! # Exact density thresholds for downward closed doubles -/

open Finset Green53ParityThreshold Green50HammingDensity Green51HammingCapacity
open scoped Classical Pointwise
namespace Green51DownwardDiameter

/-- Cardinalities of families with a downward closed double containing only cosets of dimension at most `s`. -/
def attainable (n s : ℕ) : Set ℕ :=
  { k | ∃ A : Finset (𝔽₂ n), Green50Downsets.Downward (A + A) ∧
    maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ≤ s ∧ A.card = k }

theorem even_extremum {n r : ℕ} (fits : 2 * r < n) :
    IsGreatest (attainable n (2 * r)) (∑ i ∈ range (r + 1), n.choose i) := by
  constructor
  · refine ⟨Green50Sharp.ball n r, ?_, ?_, ball_count _ _⟩
    · rw [Green51TopLayers.ball_double]; exact downward_ball _ _
    · rw [Green51TopLayers.doubled_dimension]; exact min_le_right _ _
  · rintro k ⟨A, down, dim, rfl⟩
    exact Green51DiametricSpectrum.even_count fits A ((dimension_iff_diameter A down _).mp dim)

theorem odd_extremum {n r : ℕ} (fits : 2 * r + 1 < n + 1) :
    IsGreatest (attainable (n + 1) (2 * r + 1)) (2*∑ i ∈ range (r + 1), n.choose i) := by
  constructor
  · refine ⟨cylinder (Green50Sharp.ball n r), ?_, ?_, ?_⟩
    · rw [cylinder_sum, Green51TopLayers.ball_double]
      exact downward_cylinder _ (downward_ball _ _)
    · have le := maxCosetDim_mono F (𝔽₂ (n + 1)) (Finset.coe_subset.mpr (cylinder_double (n:=n) (r:=r)))
      rw [Green51TopLayers.ball_dimension] at le
      exact le.trans (min_le_right _ _)
    · rw [cylinder_card, ball_count]
  · rintro k ⟨A, down, dim, rfl⟩
    exact Green51DiametricSpectrum.odd_count fits A ((dimension_iff_diameter A down _).mp dim)

def capacity (n s : ℕ) : ℕ :=
  if n ≤ s then 2^n else if s%2 = 0 then ∑ i ∈ range (s/2 + 1), n.choose i
  else 2*∑ i ∈ range (s/2 + 1), (n - 1).choose i

/-- The exact Green 51 capacity when the double is downward closed in the chosen coordinates. -/
theorem greatest (n s : ℕ) : IsGreatest (attainable n s) (capacity n s) := by
  by_cases full : n ≤ s
  · rw [capacity, if_pos full]
    have dim (A : AffineSubspace F (𝔽₂ n)) : Module.finrank F A.direction ≤ n := by
      simpa using Submodule.finrank_le A.direction
    refine ⟨⟨univ, ?_, ?_, by simp [𝔽₂, 𝔽, Fintype.card_pi]⟩, ?_⟩
    · have eq : (univ : Finset (𝔽₂ n)) + univ = univ := by simp
      rw [eq]
      exact fun _ _ _ _ => mem_univ _
    · refine csSup_le ⟨0, ⊥, by simp, by simp⟩ ?_
      rintro k ⟨U, _, rfl⟩
      exact (dim U).trans full
    · rintro k ⟨A, _, _, rfl⟩
      simpa [𝔽₂, 𝔽, Fintype.card_pi] using A.card_le_univ
  · by_cases even : s%2 = 0
    · rw [capacity, if_neg full, if_pos even]
      convert even_extremum (n:=n) (r:=s/2) (by omega) using 1 <;> congr 1 <;> omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [capacity, if_neg full, if_neg even, Nat.succ_sub_one]
      convert odd_extremum (n:=m) (r:=s/2) (by omega) using 1 <;> congr 1 <;> omega

/-- Feasibility at every real density, including equality and the empty family. -/
theorem density_iff (n s : ℕ) (α : ℝ) :
    (∃ A : Finset (𝔽₂ n), α ≤ (A.dens:ℝ) ∧ Green50Downsets.Downward (A + A) ∧
      maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ≤ s) ↔ α ≤ (capacity n s:ℝ)/2^n := by
  have density (A : Finset (𝔽₂ n)) : (A.dens:ℝ) = (A.card:ℝ)/2^n := by
    rw [nnratCast_dens]; simp [𝔽₂, 𝔽, Fintype.card_pi]
  constructor
  · rintro ⟨A, mass, down, dim⟩
    have h := (greatest n s).2 (show A.card ∈ attainable n s from ⟨A, down, dim, rfl⟩)
    rw [density] at mass
    exact mass.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  · intro bound
    obtain ⟨A, down, dim, size⟩ := (greatest n s).1
    exact ⟨A, by rwa [density, size], down, dim⟩

end Green51DownwardDiameter

#print axioms Green51DownwardDiameter.attainable
#print axioms Green51DownwardDiameter.even_extremum
#print axioms Green51DownwardDiameter.odd_extremum
#print axioms Green51DownwardDiameter.capacity
#print axioms Green51DownwardDiameter.greatest
#print axioms Green51DownwardDiameter.density_iff
