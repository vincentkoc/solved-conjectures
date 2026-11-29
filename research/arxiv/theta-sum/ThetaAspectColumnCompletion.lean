import ThetaReciprocalCutoff

/-! Weighted interval completion for a column of a strict lower theta cone. -/
namespace Arxiv.«2501.03234».ThetaAspectColumnCompletion
open Finset ThetaCotangentTriangle ThetaReciprocalCutoff

theorem weighted_interval {p : ℕ} [Fact p.Prime] {B : ℝ} (hB : 0≤B)
    (bound : ∀ a b : ZMod p,b≠0 → ‖kloosterman a b‖≤B)
    (hp : p%2=1) {k J l U : ℕ} (hk : k<l) (hJ : J≤l) (hU : U≤p/2) :
    |∑ j ∈ Ico l U, weight p (2*j+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)| ≤
      kernelDiscrepancy p B * ((p:ℝ)/(2*J+1)) := by
  have hD : 0≤kernelDiscrepancy p B := by unfold kernelDiscrepancy; positivity
  by_cases hl : l<U
  · rw [sum_Ico_eq_sum_range]
    let w (i : ℕ) := weight p (2*(l+i)+1)
    let g (i : ℕ) : ℝ := reciprocalSign p (2*(l+i)+1) (2*k+1)
    have hpre (m : ℕ) (hm : m≤U-l) : |∑ i ∈ range m, g i| ≤ kernelDiscrepancy p B := by
      have hv : ((2*k+1 : ℕ):ZMod p)≠0 := by
        intro h; have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this; omega
      have hi := reciprocal_interval_of_kernel hB bound hp (2*l+1) (2*k+1) m hv (by omega)
        (fun i hi => by constructor <;> omega)
      rw [Int.cast_sum] at hi
      apply le_trans (le_of_eq _) hi
      congr 1; apply sum_congr rfl; intro i h
      have hix := mem_range.mp h
      rw [ThetaCotangentTriangle.quotient_eq_reciprocal hp (by omega) (by omega) (by omega) (by omega)]
      dsimp [g]; rw [show 2*(l+i)+1=2*l+1+2*i by omega]
    have H := weighted_abs w g hD
      (ThetaCotangentTriangle.weight_pos (by omega) (by dsimp [w]; omega)).le
      (fun i hi => (ThetaCotangentTriangle.weight_pos (by omega) (by omega)).le)
      (fun i hi => ThetaCotangentTriangle.weight_antitone (by omega) (by omega) (by omega)) hpre
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ hD
    dsimp [w]; apply (weight_le (by omega) (by omega)).trans
    push_cast; gcongr
  · rw [Ico_eq_empty_of_le (by omega : U≤l),sum_empty,abs_zero]
    positivity

#print axioms weighted_interval
end Arxiv.«2501.03234».ThetaAspectColumnCompletion
