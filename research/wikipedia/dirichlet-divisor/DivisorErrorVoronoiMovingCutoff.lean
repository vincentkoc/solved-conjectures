import DivisorErrorVoronoiShortWaves
/-! Exact integration of the natural moving cutoff in the truncated Voronoï expansion. -/
noncomputable section
open Finset Real MeasureTheory
namespace DirichletDivisorProblem.VoronoiSmoothing

def coeff (n : ℕ) : ℝ := (n.divisors.card:ℝ)/(n:ℝ)^(3/4:ℝ)
def cutoffMode (n : ℕ) : ℝ → ℝ := (Set.Ici (n:ℝ)).indicator (mode n)
def polynomial (t : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊t⌋₊,coeff n * mode n t
def fixed (N : ℕ) (t : ℝ) : ℝ := ∑ n ∈ Icc 1 N,coeff n * cutoffMode n t

theorem crop (n : ℕ) {a b : ℝ} (ab : a ≤ b) (nb : (n:ℝ) ≤ b) :
    (∫ t in a..b,cutoffMode n t) = wave n (max a n) b := by
  have cb : max a (n:ℝ) ≤ b := max_le ab nb
  rw [cutoffMode,wave,intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le cb,
    MeasureTheory.integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  apply setIntegral_congr_set
  rw [Set.inter_comm,←Set.Ioc_inter_Ioi]
  exact (ae_eq_refl _).inter Ioi_ae_eq_Ici.symm

theorem integrable (n : ℕ) (a b : ℝ) : IntervalIntegrable (cutoffMode n) volume a b := by
  have C : Continuous (mode n) := by unfold mode;fun_prop
  have H := C.intervalIntegrable a b (μ:=volume)
  exact ⟨H.1.indicator measurableSet_Ici,H.2.indicator measurableSet_Ici⟩

theorem fixed_agrees {N : ℕ} {t : ℝ} (bound : ⌊t⌋₊ ≤ N) :
    fixed N t = polynomial t := by
  unfold fixed polynomial
  have sub : Icc 1 ⌊t⌋₊ ⊆ Icc 1 N := Icc_subset_Icc_right bound
  calc
    _ = ∑ n ∈ Icc 1 ⌊t⌋₊,coeff n * cutoffMode n t := by
      symm
      apply sum_subset_zero_on_sdiff sub
      · intro n hn
        have pos := (mem_Icc.mp (mem_sdiff.mp hn).1).1
        have no := (mem_sdiff.mp hn).2
        have nt : ¬(n:ℝ) ≤ t := fun h => no (mem_Icc.mpr ⟨pos,Nat.le_floor h⟩)
        simp [cutoffMode,Set.indicator,nt]
      · intro _ _;rfl
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      have np : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      have le : (n:ℝ) ≤ t := (Nat.le_floor_iff' np).mp (mem_Icc.mp hn).2
      simp [cutoffMode,Set.indicator,le]

theorem polynomial_integral {a b : ℝ} (ab : a ≤ b) :
    (∫ t in a..b,polynomial t) = ∑ n ∈ Icc 1 ⌊b⌋₊, coeff n * wave n (max a n) b := by
  calc
    _ = ∫ t in a..b,fixed ⌊b⌋₊ t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ab] at ht
      exact (fixed_agrees (Nat.floor_mono ht.2)).symm
    _ = _ := by
      unfold fixed
      rw [intervalIntegral.integral_finsetSum (fun n _ => (integrable n _ _).const_mul _)]
      apply sum_congr rfl
      intro n hn
      have np : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul,crop n ab ((Nat.le_floor_iff' np).mp (mem_Icc.mp hn).2)]

#print axioms DirichletDivisorProblem.VoronoiSmoothing.crop
#print axioms DirichletDivisorProblem.VoronoiSmoothing.integrable
#print axioms DirichletDivisorProblem.VoronoiSmoothing.fixed_agrees
#print axioms DirichletDivisorProblem.VoronoiSmoothing.polynomial_integral
end DirichletDivisorProblem.VoronoiSmoothing
