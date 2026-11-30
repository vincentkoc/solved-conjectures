import ThetaCotangentTriangle

/-! Abel transfer for monotone weights and an affine discrepancy envelope on partial sums. -/
open Finset
namespace Arxiv.«2501.03234».ThetaAffinePrefixEnvelope
open ThetaCotangentTriangle (weighted_prefix_lower)

theorem weighted (w g : ℕ → ℝ) {n : ℕ} {D E : ℝ} (hD : 0≤D) (h₀ : 0≤w 0)
    (hw : ∀ i<n,0≤w i) (hm : ∀ i,i+1<n → w (i+1)≤w i)
    (h : ∀ k≤n,|∑ i∈range k,g i|≤D+E*k) :
    |∑ i∈range n,w i*g i|≤D*w 0+E*∑ i∈range n,w i := by
  have A := weighted_prefix_lower w (fun i => E+g i) hD h₀ hw hm (fun k hk => by
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [(abs_le.mp (h k hk)).1])
  have B := weighted_prefix_lower w (fun i => E-g i) hD h₀ hw hm (fun k hk => by
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [(abs_le.mp (h k hk)).2])
  simp only [mul_add,sum_add_distrib,←sum_mul] at A
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at B
  exact abs_le.mpr ⟨by linarith only [A],by linarith only [B]⟩

end Arxiv.«2501.03234».ThetaAffinePrefixEnvelope
#print axioms Arxiv.«2501.03234».ThetaAffinePrefixEnvelope.weighted
