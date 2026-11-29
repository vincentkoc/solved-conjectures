import ThetaHardyBinomialResidual
import ThetaFiniteHardyPredictionLaw

/-! Every positive-order affine extrapolator inherits a continuous strictly increasing error CDF. -/
noncomputable section
open Filter Topology Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyBinomialErrorLaw
open ThetaHardyBinomialResidual ThetaHardyBinomialWeights ThetaHardyBinomialSamples
open ThetaFiniteHardyPredictionLaw ThetaSmoothPredictionErrors ThetaHardyPowerReflection
open ThetaDiagonalConstant ThetaNaturalPrimeMeans ThetaSignedHardyPower

def affine (k : ℕ) (d : ℝ) (z : Fin k → ℝ) :=
  diagonalConstant+∑ i : Fin k,coefficient k i*(z i-center (degree d i))

lemma lipschitz (k : ℕ) (d : ℝ) : ∃ L : NNReal,LipschitzWith L (affine k d) := by
  let K := ∑ i : Fin k,|coefficient k i|
  have b : 0≤K := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨⟨K,b⟩,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  have eq : affine k d x-affine k d y=∑ i : Fin k,coefficient k i*(x i-y i) := by
    rw [affine,affine,add_sub_add_left_eq_sub,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [Real.dist_eq,eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  change _≤K*dist x y
  rw [show K*dist x y=∑ i : Fin k,|coefficient k i| *dist x y by unfold K;rw [sum_mul]]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) (k : ℕ)
    {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    ∃ ν : ProbabilityMeasure ℝ,classLaw q r (discrepancy k d) ν := by
  let D := fun i : Fin k => degree d i
  obtain ⟨L,hL⟩ := lipschitz k d
  have J := ThetaFiniteHardyPredictionLaw.original hAP hq hr hu (D:=D) (fun i => degree_pos hd i) hL
  have eq : (fun p : ℕ => (S p:ℝ)/p-Real.log p/2-affine k d (samples D p))=discrepancy k d := by
    funext p
    have a : affine k d (samples D p)=diagonalConstant+actual k d p := by
      unfold affine samples actual
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => coefficient k j*(moment p (degree d j)-center (degree d j))) k
    rw [a,discrepancy]
    ring
  rwa [eq] at J

#print axioms original
end Arxiv.«2501.03234».ThetaHardyBinomialErrorLaw
