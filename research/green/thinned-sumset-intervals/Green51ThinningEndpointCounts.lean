import Green51HeavyCellSampling

/-! # Counting samples without the restricted or unrestricted endpoint -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51HereditaryEditRadius
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def absent_sample (n s t : ℕ) (mu ε : ℝ) :=
  (slice n s).filter fun A => ∀ B⊆A, B.card=t → ε≤|((B+B).card:ℝ)/(2:ℝ)^n-(1-exp (-mu))|

noncomputable def absent_cell (d r s t : ℕ) (mu ε : ℝ) :=
  (slice (d+r) s).filter fun A => ∀ B⊆A, B.card=t → ε≤|((B+B).card:ℝ)/(2:ℝ)^d-(1-exp (-mu))|

theorem absent_sample_bound {n s t : ℕ} (ts : t≤ s) (room : s≤2^n) (mu ε : ℝ) :
    ((absent_sample n s t mu ε).card:ℝ)/((2^n).choose s:ℝ) ≤
      ((sumset_failures n t mu ε).card:ℝ)/((2^n).choose t:ℝ) := by
  have sub : absent_sample n s t mu ε ⊆ forced_slices n s t (sumset_failures n t mu ε) := by
    intro A h
    obtain ⟨a,all⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨a,?_⟩
    intro B hB
    obtain ⟨ba,bs⟩ := mem_powersetCard.mp hB
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,bs⟩,all B ba bs⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)).trans
    (nested_fraction n s t ts room _ (filter_subset ..))

theorem absent_cell_subset {d r s t : ℕ} (capacity : 2^r*t≤ s) (mu ε : ℝ) :
    absent_cell d r s t mu ε ⊆ univ.biUnion (fun c : Cube r => cell_failures univ (cell d c) s t (cell_bad d t mu ε c)) := by
  classical
  intro A h
  obtain ⟨mem,all⟩ := mem_filter.mp h
  obtain ⟨c,heavy⟩ := heavy_cell A (capacity.trans_eq (mem_powersetCard.mp mem).2.symm)
  refine mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem,heavy,?_⟩⟩
  intro B hB
  obtain ⟨sub,bs⟩ := mem_powersetCard.mp hB
  exact in_cell_bad c (sub.trans inter_subset_right) bs (all B (sub.trans inter_subset_left) bs)

theorem absent_cell_bound {d r s t : ℕ} (room : s≤2^(d+r)) (ts : t≤2^d) (capacity : 2^r*t≤ s) (mu ε : ℝ) :
    ((absent_cell d r s t mu ε).card:ℝ)/((2^(d+r)).choose s:ℝ) ≤
      (2:ℝ)^r*(((sumset_failures d t mu ε).card:ℝ)/((2^d).choose t:ℝ)) := by
  have sub := (card_le_card (absent_cell_subset (d:=d) capacity mu ε)).trans (card_biUnion_le ..)
  have bound := sum_le_sum (s:=(univ : Finset (Cube r))) (fun c _ => local_rate room ts mu ε c)
  rw [←sum_div,sum_const,nsmul_eq_mul] at bound
  have size : (univ : Finset (Cube r)).card=2^r := by simp [Cube,Fintype.card_pi]
  rw [size,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact (div_le_div_of_nonneg_right (by exact_mod_cast sub) (by positivity)).trans bound

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.absent_sample
#print axioms Green51ThinnedSumsetInterval.absent_cell
#print axioms Green51ThinnedSumsetInterval.absent_sample_bound
#print axioms Green51ThinnedSumsetInterval.absent_cell_subset
#print axioms Green51ThinnedSumsetInterval.absent_cell_bound
