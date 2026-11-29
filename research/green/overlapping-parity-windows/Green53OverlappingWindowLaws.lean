import Green53ParityBoxCounts
import Green53CovarianceSubsequences
import Green53HammingThresholdFrequencies

/-! # Positive proportions for simultaneous central Hamming windows with arbitrary row overlaps -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology MeasureTheory ProbabilityTheory Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ → Type*} [∀ n,Fintype (J n)]

theorem frame_lower_mass (b : (n:ℕ) → I → V (J n) ≃ₗ[F] V (J n)) (c : (n:ℕ) → I → V (J n))
    (D : ℕ → ℕ) (h : ℕ → ℝ)
    (growth : Tendsto h atTop atTop) (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ)≤(h n)^2)
    (incidence : ∀ᶠ n in atTop, ∀ j:J n,
      (univ.filter (fun e:I×J n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (U:Set (EuclideanSpace ℝ I)) (op:IsOpen U) (contains:(0:EuclideanSpace ℝ I)∈U) :
    0 < liminf (fun n => ((jointLaw (b n) (c n) (h n) : ProbabilityMeasure _) : Measure _) U) atTop := by
  let w := fun (n:ℕ) (i:I) (r:V (J n)) => oneWeight (b n i) (c n i) r/h n
  have sz : ∀ᶠ n in atTop, ((rows (b n)).card:ℝ)≤Fintype.card I*(h n)^2 := by
    filter_upwards [size] with n hn
    exact (show ((rows (b n)).card:ℝ)≤(Fintype.card I:ℝ)*(Fintype.card (J n):ℝ) by exact_mod_cast rows_card (b n)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  have wid : ∀ᶠ n in atTop, ∀ i,∀ r∈rows (b n), |w n i r|≤1/h n := by
    filter_upwards [growth.eventually_gt_atTop 0] with n hp i r _
    dsimp only [w]
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (oneWeight_bound (b n i) (c n i) r) hp.le
  have st : ∀ᶠ n in atTop, 0∉rows (b n) ∧ ∀ j,(active (rows (b n)) j).card≤D n := by
    filter_upwards [incidence] with n dn
    exact ⟨rows_nonzero (b n),fun j => (rows_incidence (b n) j).trans (dn j)⟩
  simpa only [w,frame_law] using lower_near_zero (fun n => rows (b n)) w D h zero_le_one growth sparse sz wid st U op contains

theorem overlapping_windows (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n)) (c : (n:ℕ) → I → V (Fin n))
    (D : ℕ → ℕ) (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (a:I → ℝ) (ap:∀ i,0<a i) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop, η≤((univ.filter (fun x:V (Fin n) => ∀ i,
      ((n:ℝ)-2*(hammingDist (b n i x) (c n i):ℝ))/Real.sqrt n<a i)).card:ℝ)/(2:ℝ)^n := by
  have growth : Tendsto (fun n:ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have lb := frame_lower_mass b c D (fun n => Real.sqrt n) growth sparse
    (Eventually.of_forall fun n => by simp [Real.sq_sqrt (Nat.cast_nonneg n)]) (by
      filter_upwards [incidence] with n hn j
      convert hn j using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _) (below a) (below_open a) ap
  obtain ⟨η,hη,good⟩ := real_lower _ (fun n => measure_ne_top _ _) lb
  refine ⟨η,hη,?_⟩
  filter_upwards [good] with n hn
  rw [threshold_fraction,Fintype.card_fin] at hn
  convert hn using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.frame_lower_mass
#print axioms Green53CorrelatedReadings.overlapping_windows
