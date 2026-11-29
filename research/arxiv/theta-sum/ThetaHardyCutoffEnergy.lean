import ThetaHardyProductIncrements
import ThetaHardyEndpointPrimeSquares
import ThetaHardyProfileMajorants

/-! Summable weighted neighbor energies of the hyperbolic product cutoffs. -/
noncomputable section
open Filter Topology Real MeasureTheory
open scoped ENNReal
namespace Arxiv.«2501.03234».ThetaHardyCutoffEnergy
open ThetaHardyProductIncrements ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators
open ThetaProfiniteUnits ThetaHardyEndpointPowerSaving

def err (N : ℕ) (x : G) := raw N x-endpoint x
def cost (a : ℝ) (n : ℕ) (x : G) := (↑(n+1):ℝ)^a*(err (n+1) x^2+err (n+2) x^2)

lemma represented (N : ℕ) : (fun x => (cutoff N-endpoint) x)=ᵐ[haar]err N := by
  filter_upwards [Lp.coeFn_sub (cutoff N) endpoint,equals N] with x hc hr
  simpa only [Pi.sub_apply,hr,err] using hc

lemma square (N : ℕ) : Integrable (fun x => err N x^2) haar ∧
    (∫ x,err N x^2 ∂haar)=‖cutoff N-endpoint‖^2 := by
  have ae : (fun x => (cutoff N-endpoint) x^2)=ᵐ[haar](fun x => err N x^2) :=
    (represented N).mono (fun x h => congrArg (fun y : ℝ => y^2) h)
  exact ⟨((Lp.memLp (cutoff N-endpoint)).integrable_sq).congr ae,(integral_congr_ae ae.symm).trans
    (ThetaHardyEndpointPrimeSquares.haar_square _)⟩

lemma positive (a : ℝ) (n : ℕ) (x : G) : 0≤cost a n x := by unfold cost;positivity
lemma mem (a : ℝ) (n : ℕ) : Integrable (cost a n) haar :=
  (((square (n+1)).1).add (square (n+2)).1).const_mul _

theorem series {a : ℝ} (ha : a-2*saving < -1) :
    Summable (fun n => ∫ x,cost a n x ∂haar) := by
  obtain ⟨D,hD,H⟩ := power_saving
  have S := (Real.summable_nat_rpow.mpr ha).comp_injective (i:=fun n : ℕ => n+1)
    (by intro i j h;simpa using h)
  apply (S.mul_left (2*D^2)).of_nonneg_of_le (fun n => integral_nonneg (positive a n))
  intro n
  have np : (0:ℝ)<↑(n+1) := by positivity
  have v : ‖cutoff (n+2)-endpoint‖≤D*(↑(n+1):ℝ)^(-saving) :=
    (H (n+2) (by omega)).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos np
      (by exact_mod_cast Nat.le_succ (n+1)) (neg_nonpos.mpr saving_pos.le)) hD.le)
  have u := H (n+1) (Nat.succ_pos _)
  have t := add_le_add (pow_le_pow_left₀ (norm_nonneg _) u 2) (pow_le_pow_left₀ (norm_nonneg _) v 2)
  rw [show (∫ x,cost a n x ∂haar)=(↑(n+1):ℝ)^a*(‖cutoff (n+1)-endpoint‖^2+‖cutoff (n+2)-endpoint‖^2) by
    simp only [cost,integral_const_mul,integral_add (square _).1 (square _).1,(square _).2]]
  apply (mul_le_mul_of_nonneg_left t (rpow_nonneg np.le _)).trans_eq
  simp only [Function.comp_apply]
  rw [mul_pow,←rpow_mul_natCast np.le,show a-2*saving=a+(-saving)*2 by ring,rpow_add np]
  ring

theorem majorant {a : ℝ} (ha : a-2*saving < -1) :
    Integrable (fun x => ∑' n,cost a n x) haar ∧ ∀ᵐ x ∂haar,Summable (fun n => cost a n x) := by
  let f (n : ℕ) := (mem a n).toL1 (cost a n)
  have hf (n : ℕ) : (fun x => f n x)=ᵐ[haar]cost a n := (mem a n).coeFn_toL1
  have eq (n : ℕ) : ‖f n‖=∫ x,cost a n x ∂haar := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hf n] with x h
    rw [h,Real.norm_of_nonneg (positive ..)]
  have S : Summable (fun n => ‖f n‖) := (series ha).congr (fun n => (eq n).symm)
  have T := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr S)
  have out : ∀ᵐ x ∂haar,HasSum (fun n => cost a n x) ((∑' n,f n) x) := by
    filter_upwards [ae_all_iff.mpr hf,T] with x hx ht
    simpa only [←hx] using ht
  exact ⟨(L1.integrable_coeFn _).congr (out.mono (fun x h => h.tsum_eq.symm)),
    out.mono (fun x h => h.summable)⟩

#print axioms square
#print axioms series
#print axioms majorant
end Arxiv.«2501.03234».ThetaHardyCutoffEnergy
