import Green53AntipodalProfiles
import Green53TrimmedBasisVariance

/-! # Chebyshev estimate for the fraction of atypical chart distances -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Real Green53SparseFrameReadings Green53WalshSyndromeCounts Green53ExceptionalColumns Green53HeavyBasisWindows
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I] {n:ℕ}

noncomputable def atypical (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (ε:ℝ) :=
  univ.filter (fun y:V (Fin n)=>∃ i, ε ≤ |flippedRate b y i-1/2|)

theorem atypical_bound (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (np:0<n) {ε:ℝ} (ep:0<ε) :
    ((atypical b ε).card:ℝ)/(2:ℝ)^n ≤ (Fintype.card I:ℝ)/(4*ε^2*n) := by
  classical
  have pos : (0:ℝ)<n := by exact_mod_cast np
  have variance := tail_energy b (fun _=>0) (fun _=>∅) (2*ε*n) (by positivity) n (fun _=>by simp)
  have sub : atypical b ε ⊆ dropped b (fun _=>0) (fun _=>∅) (2*ε*n) := by
    intro y hy
    obtain ⟨i,hit⟩ := (mem_filter.mp hy).2
    apply (mem_dropped _ _ _ _ _).mpr ⟨i,?_⟩
    simp only [compl_empty,partialSum,Green53AlignedBallPatterns.spin_distance,Fintype.card_fin]
    have eq : (n:ℝ)-2*hammingDist (b i y) 0 = -(2*n)*(flippedRate b y i-1/2) := by
      unfold flippedRate
      field_simp [pos.ne']
      ring
    rw [eq,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2*n)]
    have m := mul_le_mul_of_nonneg_left hit (show 0≤(2:ℝ)*n by positivity)
    linarith
  have le := mul_le_mul_of_nonneg_right (show ((atypical b ε).card:ℝ)≤(dropped b (fun _=>0) (fun _=>∅) (2*ε*n)).card by exact_mod_cast card_le_card sub) (sq_nonneg (2*ε*n))
  rw [Fintype.card_fin] at variance
  have h := le.trans variance
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (le_of_mul_le_mul_right _ pos)
  nlinarith only [h]
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.atypical
#print axioms Green53DirectionalPairs.atypical_bound
