import Erdos478TolerantForecastLists
import Erdos478OracleListBounds

/-! # Error escape and the canonical image deficit for subpolynomial lists -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights GapSieve GapDensity SplittingDensity FirstCollision
open scoped Classical
noncomputable section

theorem subpolynomial_escape (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {L : ℕ → ℕ} (size : listExponent L 0) (M : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Fin (L J) → Forecast,
      fraction X (withinErrors M P (eligible J))<ε := by
  have cont := ((continuous_rpow_const (by norm_num : 0≤(1/3:ℝ))).const_mul ((M:ℝ)+1)).tendsto 0
  simp only [zero_rpow (by norm_num : (1/3:ℝ)≠0),mul_zero] at cont
  have positive : ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x := self_mem_nhdsWithin
  have small : ∀ᶠ x in 𝓝 (0:ℝ), x<1 := Iio_mem_nhds zero_lt_one
  obtain ⟨β,lo,hi,bound⟩ := (positive.and ((small.and (cont.eventually_lt_const hε)).filter_mono nhdsWithin_le_nhds)).exists
  have p : 0<β^(M+1) := pow_pos lo _
  have budget : belowExponent id L (β^(M+1)) :=
    ⟨β^(M+1)/2,(half_pos p).le,half_lt_self p,size _ (half_pos p)⟩
  exact tolerant_list_bound pit input lo hi M tendsto_id budget bound

theorem joint_list_certificate {L : ℕ} (X J M : ℕ) (P : Fin L → Forecast) {a b : ℝ}
    (bad : fraction X (withinErrors M P (eligible J))<a)
    (good : 1-b<fraction X (dyadicCertificate J)) :
    1-a-b<fraction X (fun p => (∀ i, M<primeErrors (eligible J) (P i) p) ∧ dyadicCertificate J p) := by
  have h := fraction_remove X (dyadicCertificate J) (withinErrors M P (eligible J))
  simp only [withinErrors,not_exists,not_le] at h
  linarith only [h,bad,good]

/-- Finite-valued advice obtained by reducing the canonical image size modulo the list size. -/
def imageLabel (L p : ℕ) (h : 0<L) : Fin L :=
  ⟨((Ico 1 p).image (fun k => k.factorial%p)).card%L,Nat.mod_lt _ h⟩

#print axioms subpolynomial_escape
#print axioms joint_list_certificate
#print axioms imageLabel
end
end Erdos478.CollisionPatterns
