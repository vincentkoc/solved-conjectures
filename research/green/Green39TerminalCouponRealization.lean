import Green39PrimeSquareCouponFamilies
import Green39TerminalTwoPointLaw
import Green39FiniteQuotientReadout
import Green39ThetaSpacingInput

/-! # Every first-coset limiting mixture along a critical family of cyclic groups -/

open Filter Topology Real Green39PrimeSquareCouponFamilies Green39TerminalTwoPointLaw
open Green39ThetaSpacingInput Green39QuotientCouponScales

namespace Green39TerminalCouponRealization

theorem critical (c : ℝ) (j : ℕ) :
    (index c j*fibreSize c j).sqrt=sampleSize c j := rfl

theorem mixture (input : MangoldtLimit) (c : ℝ) :
    Tendsto (index c) atTop atTop ∧
    Tendsto (fun j => atom (index c j) (fibreSize c j) (sampleSize c j) 1)
      atTop (𝓝 (exp (-exp (-c)))) ∧
    Tendsto (fun j => atom (index c j) (fibreSize c j) (sampleSize c j) 2)
      atTop (𝓝 (1-exp (-exp (-c)))) ∧
    Tendsto (fun j => tail (index c j) (fibreSize c j) (sampleSize c j)) atTop (𝓝 0) := by
  refine ⟨(indices c).2,law (window (theta_limit input) c) ?_⟩
  exact (geometry c).mono fun _ h => h.2.2

theorem prescribed {u : ℝ} (pos : 0 < u) (below : u < 1) (input : MangoldtLimit) :
    ∃ c : ℝ, Tendsto (fun j => atom (index c j) (fibreSize c j) (sampleSize c j) 1) atTop (𝓝 u) ∧
      Tendsto (fun j => atom (index c j) (fibreSize c j) (sampleSize c j) 2) atTop (𝓝 (1-u)) := by
  let c := -log (-log u)
  have neg := log_neg pos below
  have e : exp (-exp (-c))=u := by simp only [c,neg_neg,exp_log (neg_pos.mpr neg),exp_log pos]
  obtain ⟨_,one,two,_⟩ := mixture input c
  exact ⟨c,e ▸ one,e ▸ two⟩

theorem finite_order {q d k r i : ℕ} [NeZero (q*d)] (qp : 0 < q) (kp : 0 < k)
    (fits : k ≤ d) (room : 2*d ≤ r*((k+1)/2)) (small : i ≤ 2) :
    Green39IndependentSliceProbability.chance (fun A : Finset (ZMod (q*d)) =>
      Green39ListExpansionMinimum.minimum k r A=i*d) k=atom q d k i := by
  have dp := kp.trans_le fits
  have leq : d ≤ q*d := by simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ q from qp)
  have legal : k ≤ Fintype.card (ZMod (q*d)) := by simpa only [ZMod.card] using fits.trans leq
  have result := Green39FiniteQuotientReadout.chance_eq (G:=ZMod (q*d)) kp legal room (Nat.mul_le_mul_right d small)
  simpa [atom,qp,dp] using result

#print axioms finite_order
#print axioms prescribed
#print axioms critical
#print axioms mixture

end Green39TerminalCouponRealization
