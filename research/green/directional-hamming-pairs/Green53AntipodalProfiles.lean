import Green53MatchedRowsLimit
import Green53DirectionOrthants

/-! # Convergent distance proportions and the median representation profile -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings
open scoped Classical ENNReal
variable {I:Type*} [Fintype I] [DecidableEq I]

noncomputable def flippedRate {m:ℕ} (b:I→V (Fin m)≃ₗ[F]V (Fin m)) (y:V (Fin m)) (i:I) : ℝ :=
  (hammingDist (b i y) 0:ℝ)/m

theorem rate_bounds {m:ℕ} (b:I→V (Fin m)≃ₗ[F]V (Fin m)) (y:V (Fin m)) (i:I) :
    flippedRate b y i ∈ Set.Icc 0 1 := by
  by_cases zero:m=0
  · simp [flippedRate,zero]
  constructor
  · unfold flippedRate; positivity
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero zero : 0<(m:ℝ))).mpr
    exact_mod_cast (show hammingDist (b i y) 0 ≤ m by simpa using (hammingDist_le_card_fintype (x:=b i y) (y:=0)))

theorem complementary_rate {m:ℕ} (pos : 0 < m) (b:I→V (Fin m)≃ₗ[F]V (Fin m)) (y:V (Fin m)) (i:I) :
    (splitCount b y (i,false):ℝ)/m = 1-flippedRate b y i := by
  have hm : (m:ℝ)≠0 := by exact_mod_cast pos.ne'
  have card := partition_count b y i
  rw [flippedCount,Fintype.card_fin] at card
  unfold flippedRate
  have realcard : (splitCount b y (i,false):ℝ)+(hammingDist (b i y) 0:ℝ)=(m:ℝ) := by exact_mod_cast card
  field_simp [hm]
  linarith

theorem fixed_rates (m:ℕ→ℕ) (mg:Tendsto m atTop atTop)
    (b:(n:ℕ)→I→V (Fin (m n))≃ₗ[F]V (Fin (m n))) (c:(n:ℕ)→I→V (Fin (m n))) (y:(n:ℕ)→V (Fin (m n)))
    (D:ℕ→ℕ) (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt (m n)) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin (m n),(univ.filter (fun e:I×Fin (m n)=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin (m n)=>row (b n e.1) e.2))
    (u:I→ℝ) (lo:∀ i,0≤u i) (hi:∀ i,u i≤1)
    (conv:∀ i,Tendsto (fun n=>flippedRate (b n) (y n) i) atTop (𝓝 (u i))) :
    Tendsto (fun n=>medianFraction (b n) (c n) (y n)) atTop (𝓝 (∏ i,directionFactor (u i))) := by
  let s := groupMass u
  have g := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp mg)
  have en (k:I×Bool) : Tendsto (fun n=>(splitCount (b n) (y n) k:ℝ)/(Real.sqrt (m n))^2) atTop (𝓝 (s k)) := by
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases k with ⟨i,k⟩
    cases k
    · change Tendsto _ _ (𝓝 (1-u i))
      apply (tendsto_const_nhds.sub (conv i)).congr'
      filter_upwards [mg.eventually_gt_atTop 0] with n hn
      exact (complementary_rate hn _ _ _).symm
    · simpa only [flippedCount,s,groupMass,if_true,flippedRate] using conv i
  have law := split_vector_limit b c y D (fun n=>Real.sqrt (m n)) g sp
    (Eventually.of_forall fun n=>by simp [Real.sq_sqrt (Nat.cast_nonneg _)]) (by
      filter_upwards [inc] with n hn j
      convert hn j using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _) disj s en
  have z := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law (cone_frontier u lo hi)
  have realz := (ENNReal.tendsto_toReal (measure_ne_top (multivariateGaussian 0 (diagonal s)) (cone I))).comp z
  rw [←cone_mass u lo hi]
  apply realz.congr'
  filter_upwards [g.eventually_gt_atTop 0] with n hn
  exact frequency_eq (b n) (c n) (y n) hn
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.flippedRate
#print axioms Green53DirectionalPairs.rate_bounds
#print axioms Green53DirectionalPairs.complementary_rate
#print axioms Green53DirectionalPairs.fixed_rates
