import Green53MaskedHammingScores
import Green53OverlappingWindowLaws

/-! # Uniform positive mass for retained coordinates on changing slices -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings Green53HeavyBasisWindows
open scoped Classical ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def sliceWeights (b:I → V J ≃ₗ[F] V J) (c:I → V J) (z:V J)
    (L:Finset J) (S:I → Finset J) (h:ℝ) (i:I) (r:V J) :=
  coefficient (S i) (fun j => mask L (row (b i) j)) (signedWeight (b i) (c i) z) r/h

theorem slice_count (b:I → V J ≃ₗ[F] V J) (c:I → V J) (z:V J)
    (L:Finset J) (S:I → Finset J) (h a:ℝ) :
    (((vectorLaw (selected_rows b L S) (sliceWeights b c z L S h) : ProbabilityMeasure _) : Measure _)
      (below (fun _ : I => a))).toReal =
    ((univ.filter (fun y:V J => ∀ i,partialSum (S i) (c i) (b i (z+mask L y))/h<a)).card:ℝ)/
      (2:ℝ)^Fintype.card J := by
  classical
  unfold vectorLaw
  rw [ProbabilityMeasure.coe_mk,cube_fraction _ _ (below_open _).measurableSet]
  simp only [Fintype.card_fun,V,show Fintype.card F=2 by decide,Nat.cast_pow,Nat.cast_ofNat]
  congr 2
  apply congrArg Finset.card
  ext y
  simp only [mem_filter,mem_univ,true_and,below,Set.mem_setOf_eq]
  constructor
  · intro hyp i
    rw [←scaled_projection b c z y h L S i]
    exact hyp i
  · intro hyp i
    exact (scaled_projection b c z y h L S i).trans_lt (hyp i)

theorem slice_frequency (b:(n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:(n:ℕ) → I → V (Fin n)) (z:(n:ℕ) → V (Fin n))
    (L:(n:ℕ) → Finset (Fin n)) (S:(n:ℕ) → I → Finset (Fin n)) (D:ℕ → ℕ)
    (nz:∀ n i,∀ j∈S n i, mask (L n) (row (b n i) j)≠0)
    (inj:∀ n i, Set.InjOn (fun j => mask (L n) (row (b n i) j)) (S n i))
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop,∀ j∈L n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (a:ℝ) (ap:0<a) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop,η≤((univ.filter (fun y:V (Fin n) => ∀ i,
      partialSum (S n i) (c n i) (b n i (z n+mask (L n) y))/Real.sqrt n<a)).card:ℝ)/(2:ℝ)^n := by
  let A := fun n => selected_rows (b n) (L n) (S n)
  let w := fun n => sliceWeights (b n) (c n) (z n) (L n) (S n) (Real.sqrt n)
  have growth : Tendsto (fun n:ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have size : ∀ᶠ n in atTop, ((A n).card:ℝ)≤(Fintype.card I:ℝ)*(Real.sqrt n)^2 := by
    filter_upwards with n
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast (selected_size (b n) (L n) (S n)).trans_eq (by simp)
  have width : ∀ᶠ n in atTop,∀ i,∀ r∈A n,|w n i r|≤1/Real.sqrt n := by
    filter_upwards [growth.eventually_gt_atTop 0] with n hp i r _
    dsimp only [w,sliceWeights]
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (coefficient_bound _ _ _ _ (inj n i)
      (fun j _ => signedWeight_bound _ _ _ j)) hp.le
  have structure_ok : ∀ᶠ n in atTop,0∉A n ∧ ∀ j,(active (A n) j).card≤D n := by
    filter_upwards [incidence] with n hn
    refine ⟨selected_nonzero _ _ _ (nz n),selected_degree _ _ _ _ ?_⟩
    intro j hj
    convert hn j hj using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  have lb := lower_near_zero A w D (fun n => Real.sqrt n) zero_le_one growth sparse size width structure_ok
    (below (fun _ : I => a)) (below_open _) (fun _ => ap)
  obtain ⟨η,ep,good⟩ := real_lower _ (fun n => measure_ne_top _ _) lb
  refine ⟨η,ep,?_⟩
  filter_upwards [good] with n hn
  change η≤(((vectorLaw (selected_rows (b n) (L n) (S n)) (sliceWeights (b n) (c n) (z n) (L n) (S n) (Real.sqrt n)) : ProbabilityMeasure _) : Measure _) (below (fun _ : I => a))).toReal at hn
  rw [slice_count,Fintype.card_fin] at hn
  convert hn using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.sliceWeights
#print axioms Green53ExceptionalColumns.slice_count
#print axioms Green53ExceptionalColumns.slice_frequency
