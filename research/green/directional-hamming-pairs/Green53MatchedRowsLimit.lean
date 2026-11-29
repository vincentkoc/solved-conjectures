import Green53PairedFrameGram
import Green53MedianPairScores
import Green53CorrelatedFrameGaussian

/-! # Gaussian limit for the matched and flipped rows of every chart -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings
open scoped Classical ENNReal
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem flippedCount {J:Type*} [Fintype J] (b:I→V J≃ₗ[F]V J) (y:V J) (i:I) :
    splitCount b y (i,true)=hammingDist (b i y) 0 := by simp [splitCount,hammingDist]

theorem partition_count {J:Type*} [Fintype J] (b:I→V J≃ₗ[F]V J) (y:V J) (i:I) :
    splitCount b y (i,false)+splitCount b y (i,true)=Fintype.card J := by
  classical
  simpa [splitCount] using
    (card_filter_add_card_filter_not (s:=(univ:Finset J)) (fun j=>(b i y) j=0))

theorem split_vector_limit {J:ℕ→Type*} [∀ n,Fintype (J n)]
    (b:(n:ℕ)→I→V (J n)≃ₗ[F]V (J n)) (c:(n:ℕ)→I→V (J n)) (y:(n:ℕ)→V (J n))
    (D:ℕ→ℕ) (h:ℕ→ℝ) (g:Tendsto h atTop atTop) (sparse:Tendsto (fun n=>(D n:ℝ)/h n) atTop (𝓝 0))
    (size:∀ᶠ n in atTop,(Fintype.card (J n):ℝ)≤(h n)^2)
    (inc:∀ᶠ n in atTop,∀ j:J n,(univ.filter (fun e:I×J n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×J n=>row (b n e.1) e.2))
    (s:I×Bool→ℝ) (conv:∀ p,Tendsto (fun n=>(splitCount (b n) (y n) p:ℝ)/(h n)^2) atTop (𝓝 (s p))) :
    Tendsto (fun n=>vectorLaw (rows (b n)) (fun p r=>splitWeight (b n) (c n) (y n) p r/h n)) atTop
      (𝓝 (⟨multivariateGaussian 0 (diagonal s),inferInstance⟩ : ProbabilityMeasure _)) := by
  classical
  apply vector_gaussian _ _ D h (K:=Fintype.card I) (C:=1) zero_le_one g sparse
  · filter_upwards [size] with n hn
    exact (show ((rows (b n)).card:ℝ)≤(Fintype.card I:ℝ)*Fintype.card (J n) by exact_mod_cast rows_card (b n)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  · filter_upwards [g.eventually_gt_atTop 0] with n hp p r _
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (split_bound _ _ _ _ _) hp.le
  · filter_upwards [inc] with n hn
    exact ⟨rows_nonzero (b n),fun j=>(rows_incidence (b n) j).trans (hn j)⟩
  · intro p q
    by_cases eq:p=q
    · subst q
      rw [diagonal_apply_eq]
      apply (conv p).congr'
      filter_upwards [disj] with n hn
      rw [split_gram (b n) (c n) (y n) (h n) hn,diagonal_apply_eq]
    · apply tendsto_const_nhds.congr'
      filter_upwards [disj] with n hn
      rw [split_gram _ _ _ _ hn,diagonal_apply_ne _ eq,diagonal_apply_ne _ eq]

noncomputable def medianFraction {J:Type*} [Fintype J] (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J) : ℝ :=
  ((univ.filter (fun x:V J=>∀ i,Fintype.card J/2<hammingDist (b i x) (c i) ∧
    Fintype.card J/2<hammingDist (b i (x+y)) (c i))).card:ℝ)/(2:ℝ)^(Fintype.card J)

theorem frequency_eq {J:Type*} [Fintype J] (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J) {h:ℝ} (hp:0<h) :
    (((vectorLaw (rows b) (fun p r=>splitWeight b c y p r/h):ProbabilityMeasure _) :Measure _) (cone I)).toReal=
      medianFraction b c y := by
  classical
  change (((PMF.uniformOfFintype (V J)).map (vectorScore (rows b) (fun p r=>splitWeight b c y p r/h))).toMeasure (cone I)).toReal=_
  rw [cube_fraction _ _ (cone_open (I:=I)).measurableSet]
  unfold medianFraction
  simp only [median_pair b c y _ hp,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.flippedCount
#print axioms Green53DirectionalPairs.partition_count
#print axioms Green53DirectionalPairs.split_vector_limit
#print axioms Green53DirectionalPairs.medianFraction
#print axioms Green53DirectionalPairs.frequency_eq
