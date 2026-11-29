import Green53WalshScalarLaw
import Green53WalshFrameProjections

/-! # Gaussian laws for prescribed projections of distances in linear Hamming charts -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology MeasureTheory ProbabilityTheory Green53SparseFrameReadings
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def distanceLaw (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ) (h : ℝ) :
    ProbabilityMeasure ℝ :=
  let μ := (PMF.uniformOfFintype (V J)).map (fun x =>
    (∑ i,z i*((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ)))/h)
  ⟨μ.toMeasure,inferInstance⟩

theorem distanceLaw_eq (b : I → V J ≃ₗ[F] V J) (c : I → V J) (z : I → ℝ) (h : ℝ) :
    distanceLaw b c z h = law (rows b) (fun r => theta b c z r/h) := by
  have e : (fun x => (∑ i,z i*((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ)))/h) =
      sample (rows b) (fun r => theta b c z r/h) := by
    funext x
    rw [←frame_projection b c z x]
    simp only [sample,sum_div,div_mul_eq_mul_div]
  apply Subtype.ext
  exact congrArg (fun f : V J → ℝ => ((PMF.uniformOfFintype (V J)).map f).toMeasure) e

theorem distance_gaussian {J : ℕ → Type*} [∀ n,Fintype (J n)]
    (b : (n:ℕ) → I → V (J n) ≃ₗ[F] V (J n)) (c : (n:ℕ) → I → V (J n)) (z : I → ℝ)
    (D : ℕ → ℕ) (h : ℕ → ℝ) (growth : Tendsto h atTop atTop)
    (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, (Fintype.card (J n):ℝ)≤(h n)^2)
    (incidence : ∀ᶠ n in atTop, ∀ j:J n,
      (univ.filter (fun e:I×J n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (v : NNReal) (variance : Tendsto (fun n => ∑ r∈rows (b n),(theta (b n) (c n) z r/h n)^2)
       atTop (𝓝 (v:ℝ))) :
    Tendsto (fun n => distanceLaw (b n) (c n) z (h n)) atTop
      (𝓝 (⟨gaussianReal 0 v,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  simp_rw [distanceLaw_eq]
  apply scalar_gaussian (fun n => rows (b n)) _ D h (K:=(Fintype.card I:ℝ))
    (C:=∑ i,|z i|) (sum_nonneg fun i _ => abs_nonneg _) growth sparse _ _ _ v variance
  · filter_upwards [size] with n sz
    exact (show ((rows (b n)).card:ℝ)≤(Fintype.card I:ℝ)*(Fintype.card (J n):ℝ) by exact_mod_cast rows_card (b n)).trans
      (mul_le_mul_of_nonneg_left sz (by positivity))
  · filter_upwards [growth.eventually_gt_atTop 0] with n hn r _
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (theta_bound (b n) (c n) z r) hn.le
  · filter_upwards [incidence] with n deg
    exact ⟨rows_nonzero (b n),fun j => (rows_incidence (b n) j).trans (deg j)⟩
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.distanceLaw
#print axioms Green53WalshSyndromeCounts.distanceLaw_eq
#print axioms Green53WalshSyndromeCounts.distance_gaussian
