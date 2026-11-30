import TauInfiniteParityDensity

/-! # The Euler product for the nonvanishing density of Ramanujan's tau-function -/

open Filter Finset
open scoped Topology
namespace RamanujanTau.ZeroDensity

noncomputable def nonzeroCount (X : ℕ) : ℕ := ((Icc 1 X).filter fun n => τ n ≠ 0).card

lemma count_partition (X : ℕ) : nonzeroCount X + zeroCount X = X := by
  classical
  simpa [nonzeroCount,zeroCount,add_comm] using
    (card_filter_add_card_filter_not (s := Icc 1 X) (p := fun n => τ n = 0))

lemma count_eq_good (hs : ∀ n : ℕ, 0 < n → (τ n ≠ 0 ↔ EvenAt zeroPrimes n)) (X : ℕ) :
    nonzeroCount X = (goodSet zeroPrimes X).card := by
  classical
  unfold nonzeroCount
  congr 1
  ext n
  by_cases h : 0 < n
  · simp [hs n h, goodSet]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h
    simp [goodSet]

/-- A positive limiting Euler product gives a bound uniform in the input cutoff, including
cutoffs below the prime truncation. -/
theorem truncation_error {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hd : 0 < density P)
    (K X : ℕ) (hX : 0 < X) :
    0 ≤ (((goodSet (↑(cut P K)) X).card:ℝ) - (goodSet P X).card)/X ∧
    (((goodSet (↑(cut P K)) X).card:ℝ) - (goodSet P X).card)/X ≤
      mass (cut P K)/density P - 1 := by
  have hg : goodSet P X ⊆ goodSet (↑(cut P K)) X := good_anti (fun p hp => (mem_cut.mp hp).2) X
  have hc : ((goodSet P X).card:ℝ) ≤ (goodSet (↑(cut P K)) X).card := by exact_mod_cast card_le_card hg
  refine ⟨div_nonneg (sub_nonneg.mpr hc) (by positivity),?_⟩
  rcases le_total K X with h | h
  · have z := finite_loss (cut_mono P h) (cut_prime hP X) X hX
    rw [cut_at_cutoff] at z
    rw [sub_div]
    have tr := div_le_div_of_nonneg_left (mass_pos (cut_prime hP K)).le hd (density_bounds hP X).2
    linarith
  · have hs := good_anti (P := (↑(cut P X))) (Q := (↑(cut P K))) (cut_mono P h) X
    rw [cut_at_cutoff] at hs
    rw [Finset.Subset.antisymm hs hg,sub_self,zero_div]
    linarith [((le_div_iff₀ hd).mpr (by simpa using (density_bounds hP K).2) :
      1 ≤ mass (cut P K)/density P)]

/-- Given the exact local prime-power law, the ordinary density of the original nonzero
coefficients is the Euler product over the primes with zero coefficient. -/
theorem coefficient_densities (hs : ∀ n : ℕ, 0 < n → (τ n ≠ 0 ↔ EvenAt zeroPrimes n)) :
    Tendsto (fun X : ℕ => (nonzeroCount X:ℝ)/X) atTop (𝓝 (density zeroPrimes)) ∧
    Tendsto (fun X : ℕ => (zeroCount X:ℝ)/X) atTop (𝓝 (1 - density zeroPrimes)) := by
  have hn : Tendsto (fun X : ℕ => (nonzeroCount X:ℝ)/X) atTop (𝓝 (density zeroPrimes)) := by
    simpa only [count_eq_good hs] using (density_evenAt (P := zeroPrimes) (fun p hp => hp.1))
  refine ⟨hn,(tendsto_const_nhds.sub hn).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX
  have eq : (nonzeroCount X:ℝ) + zeroCount X = X := by exact_mod_cast count_partition X
  have h : (X:ℝ) ≠ 0 := by positivity
  change 1 - _ / (X:ℝ) = _
  field_simp
  linarith

/-- A single exceptional prime p forces a limiting zero proportion of at least 1/(p+1). -/
theorem zero_density_lower {p : ℕ} (hp : p ∈ zeroPrimes) :
    1/((p:ℝ)+1) ≤ 1 - density zeroPrimes := by
  have h : {p} ⊆ cut zeroPrimes p := singleton_subset_iff.mpr (mem_cut.mpr ⟨le_rfl,hp⟩)
  have z := (density_bounds (P := zeroPrimes) (fun _ h => h.1) p).2.trans
    (mass_mono h (cut_prime (fun _ h => h.1) p))
  simp only [mass,prod_singleton,factor] at z
  have eq : (p:ℝ)/(p+1)+1/(p+1)=1 := by field_simp
  linarith

#print axioms RamanujanTau.ZeroDensity.count_partition
#print axioms RamanujanTau.ZeroDensity.count_eq_good
#print axioms RamanujanTau.ZeroDensity.truncation_error
#print axioms RamanujanTau.ZeroDensity.coefficient_densities
#print axioms RamanujanTau.ZeroDensity.zero_density_lower
end RamanujanTau.ZeroDensity
