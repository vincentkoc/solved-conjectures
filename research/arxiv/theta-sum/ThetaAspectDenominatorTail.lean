import ThetaAspectColumns
import ThetaAspectColumnCompletion
import ThetaContractedThetaRows

/-! Uniform denominator truncation for every aspect ratio. -/
namespace Arxiv.«2501.03234».ThetaAspectDenominatorTail
open Finset Real ThetaCotangentTriangle ThetaReciprocalCutoff ThetaContractedThetaRows ThetaAspectColumns
noncomputable section

def strip (p Y J : ℕ) := 2/(p:ℝ)*∑ j∈range J,weight p (2*j+1)*
  ∑ k∈range (start j Y),weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)

theorem bound {p Y J : ℕ} [Fact p.Prime] {B : ℝ} (hB : 0≤B)
    (hK : ∀ a b : ZMod p,b≠0 → ‖kloosterman a b‖≤B)
    (hp : p%2=1) (hY : 0<Y) (hJ : J≤p/2) :
    |retained p Y-strip p Y J|≤2*kernelDiscrepancy p B*p*harmonic (p/2)/(2*J+1) := by
  let N := p/2
  let w (j : ℕ) := weight p (2*j+1)
  let g (j k : ℕ) : ℝ := reciprocalSign p (2*j+1) (2*k+1)
  let E := kernelDiscrepancy p B*((p:ℝ)/(2*J+1))
  have hD : 0≤kernelDiscrepancy p B := by unfold kernelDiscrepancy;positivity
  have hE : 0≤E := by dsimp only [E];positivity
  have hp0 : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have tr : ∑ j∈Ico J N,w j*∑ k∈range (start j Y),w k*g j k =
      ∑ k∈range N,w k*∑ j∈Ico (max J (first Y k)) N,w j*g j k := by
    simp_rw [mul_sum]
    unfold ThetaContractedThetaRows.start
    rw [ThetaAspectColumns.transpose hY]
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro j _;ring
  change |2/(p:ℝ)*(∑ j∈range N,w j*∑ k∈range (start j Y),w k*g j k) -
    2/(p:ℝ)*(∑ j∈range J,w j*∑ k∈range (start j Y),w k*g j k)|≤_
  rw [←mul_sub,←sum_Ico_eq_sub _ hJ,tr,abs_mul,abs_of_nonneg (by positivity : 0≤2/(p:ℝ))]
  have H : |∑ k ∈ range N,w k*∑ j∈Ico (max J (first Y k)) N,w j*g j k|≤((p:ℝ)*harmonic N)*E := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (weight_mass (le_refl (p/2))) hE)
    rw [sum_mul];apply sum_le_sum;intro k hk
    have hl : k<N := mem_range.mp hk
    have hw : 0≤w k := (weight_pos (by omega) (by dsimp [N] at hl;omega)).le
    rw [abs_mul,abs_of_nonneg hw];apply mul_le_mul_of_nonneg_left _ hw
    exact ThetaAspectColumnCompletion.weighted_interval hB hK hp
      ((first_gt hY k).trans_le (le_max_right ..)) (le_max_left ..) le_rfl
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤2/(p:ℝ))).trans
  dsimp [E,N];apply le_of_eq;field_simp

#print axioms bound
end
end Arxiv.«2501.03234».ThetaAspectDenominatorTail
