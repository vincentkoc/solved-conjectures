import Green53WalshJointFrameLaw
import Green53GaussianOrthants

/-! # Product normal frequencies for strict simultaneous Hamming thresholds -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology MeasureTheory ProbabilityTheory Green53SparseFrameReadings
open scoped Classical
variable {I : Type*} [Fintype I]

theorem threshold_fraction {J : Type*} [Fintype J] (b : I → V J ≃ₗ[F] V J) (c : I → V J)
    (h:ℝ) (a:I → ℝ) :
    (((jointLaw b c h : ProbabilityMeasure _) : Measure _) (below a)).toReal =
      ((univ.filter (fun x : V J => ∀ i, ((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/h<a i)).card:ℝ)/(2:ℝ)^(Fintype.card J) := by
  classical
  simp only [jointLaw,ProbabilityMeasure.coe_mk]
  rw [←PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) (below_open a).measurableSet,
    PMF.uniformOfFintype, PMF.toMeasure_uniformOfFinset_apply _ _ (Set.to_countable _).measurableSet]
  simp [ENNReal.toReal_div,Fintype.card_subtype,Fintype.card_fun,jointValue,below,V,
    show Fintype.card F=2 by decide]
  have eqFilter {p q : V J → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
      (s : Finset (V J)) (eq : p=q) : @Finset.filter _ p dp s = @Finset.filter _ q dq s := by
    subst q
    rw [Subsingleton.elim dp dq]
  apply congrArg Finset.card
  apply eqFilter
  rfl

theorem product_frequency (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c : (n:ℕ) → I → V (Fin n)) (D : ℕ → ℕ)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (apart : ∀ᶠ n in atTop, Function.Injective (fun e:I×Fin n => row (b n e.1) e.2))
    (a:I → ℝ) :
    Tendsto (fun n : ℕ => ((univ.filter (fun x : V (Fin n) => ∀ i,
      ((n:ℝ)-2*(hammingDist (b n i x) (c n i):ℝ))/Real.sqrt n<a i)).card:ℝ)/(2:ℝ)^n)
      atTop (𝓝 (∏ i,(gaussianReal 0 1 (Set.Iio (a i))).toReal)) := by
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (joint_standard b c D sparse incidence apart) (below_frontier a)
  have e := (ENNReal.tendsto_toReal (measure_ne_top (stdGaussian (EuclideanSpace ℝ I)) (below a))).comp lim
  simp only [Function.comp_def] at e
  simp_rw [threshold_fraction,Fintype.card_fin] at e
  change Tendsto _ _ (𝓝 ((stdGaussian (EuclideanSpace ℝ I) (below a)).toReal)) at e
  rw [below_mass,ENNReal.toReal_prod] at e
  apply Filter.Tendsto.congr' _ e
  filter_upwards with n
  congr! 12 <;> first | rfl | exact Subsingleton.elim _ _

theorem middle_frequency (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c : (n:ℕ) → I → V (Fin n)) (D : ℕ → ℕ)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (apart : ∀ᶠ n in atTop, Function.Injective (fun e:I×Fin n => row (b n e.1) e.2)) :
    Tendsto (fun n : ℕ => ((univ.filter (fun x : V (Fin n) => ∀ i,
      n/2<hammingDist (b n i x) (c n i))).card:ℝ)/(2:ℝ)^n) atTop (𝓝 ((1/2:ℝ)^(Fintype.card I))) := by
  have lim := product_frequency b c D sparse incidence apart (fun _ => 0)
  simp only [half_line,prod_const,card_univ] at lim
  apply Filter.Tendsto.congr' _ lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  apply forall_congr'
  intro i
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)),zero_mul,sub_lt_zero]
  have cast : (n:ℝ)<2*(hammingDist (b n i x) (c n i):ℝ) ↔ n<2*hammingDist (b n i x) (c n i) := by exact_mod_cast Iff.rfl
  rw [cast]
  omega
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.threshold_fraction
#print axioms Green53WalshSyndromeCounts.product_frequency
#print axioms Green53WalshSyndromeCounts.middle_frequency
