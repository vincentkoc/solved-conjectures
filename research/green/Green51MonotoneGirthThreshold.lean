import Green51UpperLayerCircuits
import Green51UpperLayerFlats

/-! # The sharp rank threshold for increasing direction sets -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- Every increasing family meeting all codimension-`d` kernels contains the same odd relation. -/
theorem common_circuit {n d g : ℕ} (pos : 0 < g) (odd : Odd g) (room : g ≤ n + 1)
    (fits : n ≤ d * g) (least : ∀ s, Odd s → n ≤ d * s → g ≤ s) :
    ∃ C, Green51GirthFrame.ShortestOddCircuit (topLayers n d) C ∧ C.card = g ∧
      ∀ D : Finset (𝔽₂ n), Upward D →
        (∀ W : Submodule F (𝔽₂ n), n ≤ Module.finrank F W + d → ∃ x ∈ W, x ∈ D) → C ⊆ D := by
  obtain ⟨C, isCircuit, count⟩ := circuit pos odd room fits least
  exact ⟨C, isCircuit, count, fun D up hit => isCircuit.1.trans ((hits_iff D up).mp hit)⟩


/-- Sharp rank threshold for an upward closed family to meet every kernel of codimension at most
`d` while avoiding odd zero sums shorter than `2t + 3`. -/
theorem monotone_threshold (n d t : ℕ) (hd : 0 < d) :
    (∃ D : Finset (𝔽₂ n), Upward D ∧
      (∀ W : Submodule F (𝔽₂ n), n ≤ Module.finrank F W + d → ∃ x ∈ W, x ∈ D) ∧
        ∀ R ⊆ D, Odd R.card → (∑ x ∈ R, x) = 0 → 2 * t + 3 ≤ R.card) ↔ d * (2 * t + 1) < n := by
  constructor
  · rintro ⟨D, up, hit, girth⟩
    by_contra! fits
    obtain ⟨C, spec, law⟩ := all_ranks n d hd
    have short := (law (2 * t + 1) ⟨t, rfl⟩).mpr fits
    have lower := girth C (spec.1.trans ((hits_iff D up).mp hit)) spec.2.1 spec.2.2.1
    omega
  · intro high
    refine ⟨topLayers n d, top_upward n d, ((hits_iff _ (top_upward n d)).mpr Subset.rfl), ?_⟩
    intro R sub o z
    by_contra! small
    obtain ⟨a, ha⟩ := o
    have cov := odd_rank_bound R sub ⟨a, ha⟩ z
    have le := Nat.mul_le_mul_left d (show R.card ≤ 2 * t + 1 by omega)
    omega

end Green51TopLayers

#print axioms Green51TopLayers.common_circuit
#print axioms Green51TopLayers.monotone_threshold
