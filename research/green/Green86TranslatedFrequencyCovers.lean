import Green86DilationCoveredPieces
import Green86DilationMeasureTail
import Green86DyadicFrequencyDensity

/-! Allocate an exceptional-set budget to each translated piece and
choose a single dilation for their union. -/

namespace Green86TranslatedFrequencyCovers

open MeasureTheory Finset Green86DilationCoveredPieces Green86DilationIntervalTransfer
  Green86DilationAffineSets Green86LacunaryDilations Green86DilationThresholds
  Green86DilationMeasureTail Green86DyadicFrequencyDensity

variable {J : Type*}

/-- Different pieces may use different dyadic tail levels and different centers. -/
theorem simultaneous (P : Finset ℤ) (F : Finset J) (A : J → Finset ℕ) (b : J → ℤ)
    (L s : J → ℕ) (covers : P ⊆ F.biUnion (fun j => affine (integers (A j)) (b j) 1))
    (sizes : ∀ j∈F, (A j).card ≤ P.card) (ne : ∀ j∈F, (A j).Nonempty)
    (pos : ∀ j∈F, ∀ i∈A j, 0 < i) (hL : ∀ j∈F, 0 < L j)
    (rows : ∀ j∈F, overlap (A j) (L j))
    (risk : ∑ j ∈ F, 2*((A j).card:ℝ)/(2:ℝ)^s j < 1) :
    ∃ θ ∈ Set.Ico (0:ℝ) 1, ∀ t : ℝ,
      Green86.numInInterval P θ t ≤ ∑ j ∈ F, 2*steps (L j) (s j) := by
  classical
  let E (j : J) := exceptional (A j) (2*steps (L j) (s j))
  let U := ⋃ j ∈ F, E j
  have measureU : volume U < volume (Set.Ico (0:ℝ) 1) := by
    have h := measure_biUnion_finset_le (μ := volume) F E
    refine h.trans_lt ?_
    calc
      _ ≤ ∑ j ∈ F, ENNReal.ofReal (2*((A j).card:ℝ)/(2:ℝ)^s j) :=
        sum_le_sum fun j hj => tail_bound (pos j hj) (ne j hj) (hL j hj) (rows j hj) (s j)
      _ = ENNReal.ofReal (∑ j ∈ F, 2*((A j).card:ℝ)/(2:ℝ)^s j) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ < volume (Set.Ico (0:ℝ) 1) := by
        rw [Real.volume_Ico,sub_zero]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr risk
  have miss : ¬(Set.Ico (0:ℝ) 1 ⊆ U) := fun subset =>
    (not_le.mpr measureU) (measure_mono subset)
  obtain ⟨θ,inside,good⟩ := Set.not_subset.mp miss
  refine ⟨θ,inside,fun t => ?_⟩
  apply (count_le P F _ covers (fun j hj => by
    rw [size _ _ one_ne_zero,card_integers]; exact sizes j hj) θ t).trans
  apply sum_le_sum
  intro j hj
  have safe : θ ∉ E j := fun h => good (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩)
  have each : ∀ t : ℝ, Green86.numInInterval (integers (A j)) θ t ≤ 2*steps (L j) (s j) := by
    intro z
    by_contra! bad
    exact safe ⟨inside,z,bad⟩
  simpa using (show Green86.numInInterval (affine (integers (A j)) (b j) 1) (θ/(1:ℤ)) t
    ≤ 2*steps (L j) (s j) by rw [exact_count _ _ one_ne_zero]; exact each _)

/-- Dyadic occupation can be estimated separately after translating each piece.
The logarithm depends on their total size, counting overlap with multiplicity. -/
theorem thin_cover (P : Finset ℤ) (F : Finset J) (A : J → Finset ℕ) (b : J → ℤ)
    (m : J → ℕ) (covers : P ⊆ F.biUnion (fun j => affine (integers (A j)) (b j) 1))
    (sizes : ∀ j∈F, (A j).card ≤ P.card) (ne : ∀ j∈F, (A j).Nonempty)
    (pos : ∀ j∈F, ∀ i∈A j, 0 < i) (thin : ∀ j∈F, Thin (A j) (m j)) :
    ∃ θ ∈ Set.Ico (0:ℝ) 1, ∀ t : ℝ, Green86.numInInterval P θ t ≤
      4*(∑ j ∈ F, (1+4*m j))*(Nat.log 2 (∑ j ∈ F, (A j).card)+2) := by
  let W := ∑ j ∈ F, (A j).card
  let s := Nat.log 2 W+2
  have risk : (∑ j ∈ F, 2*((A j).card:ℝ)/(2:ℝ)^s) < 1 := by
    rw [←sum_div,←mul_sum,div_lt_one (by positivity)]
    simpa [W,s] using log_step W
  obtain ⟨θ,inθ,bound⟩ := simultaneous P F A b (fun j => 1+4*m j) (fun _ => s) covers sizes
    ne pos (fun _ _ => by omega) (fun j hj => overlap_of_thin (thin j hj) (pos j hj)) risk
  refine ⟨θ,inθ,fun t => (bound t).trans_eq ?_⟩
  change (∑ j ∈ F, 2*((2*(1+4*m j))*s)) = 4*(∑ j ∈ F, (1+4*m j))*s
  rw [mul_sum,sum_mul]
  apply sum_congr rfl; intro j _; ring

end Green86TranslatedFrequencyCovers

#print axioms Green86TranslatedFrequencyCovers.simultaneous
#print axioms Green86TranslatedFrequencyCovers.thin_cover
