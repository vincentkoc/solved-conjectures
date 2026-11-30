import ThetaInitialCompletion
import ThetaKloostermanSliceMoment
import ThetaWeightedFourthCompletion

/-! Length-sensitive completion of an initial reciprocal sum using the fourth Kloosterman moment. -/
noncomputable section
open Finset Real Complex
namespace Arxiv.«2501.03234».ThetaFourthMomentReciprocalPrefixes
open ThetaReciprocalPrefixes (recipSum)
open ThetaIntervalKernel
open ThetaFourier
open ThetaReciprocalCutoff (kloosterman)
variable {p : ℕ} [Fact p.Prime]

theorem original {N : ℕ} (hp : p%2=1) (hN : N<p) {a : ZMod p} (nz : a≠0) :
    ‖recipSum N a‖^4≤3*(p:ℝ)^2*(N+1)*(1+(harmonic (p/2):ℝ))^3 := by
  let w (t : ZMod p) := ‖series (N+1) (-t)‖
  let f (t : ZMod p) := ‖kloosterman t a‖
  let W := ∑ t : ZMod p,w t
  let H : ℝ := harmonic (p/2)
  have W0 : 0≤W := sum_nonneg (fun _ _ => norm_nonneg _)
  have W1 : W≤(p:ℝ)*(1+H) := by
    dsimp only [W,w,H]
    rw [←sum_erase_add _ _ (mem_univ (0:ZMod p))]
    simp only [neg_zero,series_zero,Complex.norm_natCast]
    have h := sum_le_sum (s:=univ.erase (0:ZMod p)) (fun t ht =>
      (series_le_weight (N+1) (neg_ne_zero.mpr (mem_erase.mp ht).1)).trans_eq (weight_neg t))
    have hlen : (N:ℝ)+1≤p := by exact_mod_cast hN
    push_cast
    linarith only [h.trans (weight_mass hp),hlen]
  have e := congrArg norm (ThetaInitialCompletion.completed hN a)
  rw [norm_mul,Complex.norm_natCast] at e
  have A : (p:ℝ)*‖recipSum N a‖≤∑ t : ZMod p,w t*f t := by
    simpa only [w,f,norm_mul] using e.le.trans (norm_sum_le ..)
  have U := ThetaWeightedFourthCompletion.fourth (univ : Finset (ZMod p)) w f (M:=N+1)
    (fun t _ => norm_nonneg _) (fun t _ => by simpa only [w,Nat.cast_add,Nat.cast_one] using series_le_length (N+1) (-t))
  have cap := ThetaKloostermanSliceMoment.original nz
  have L := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) A 4).trans U
  have v : (W^3*((N:ℝ)+1))*(∑ t : ZMod p,f t^4)≤
      (((p:ℝ)*(1+H))^3*((N:ℝ)+1))*(3*(p:ℝ)^3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ W0 W1 3) (by positivity))
      cap (sum_nonneg (fun _ _ => by positivity)) (by have := W0.trans W1;positivity)
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply (mul_le_mul_iff_right₀ (pow_pos pp 4)).mp
  calc (p:ℝ)^4*‖recipSum N a‖^4=((p:ℝ)*‖recipSum N a‖)^4 := (mul_pow ..).symm
       _≤_ := L.trans v
       _=_ := by dsimp only [H];ring

end Arxiv.«2501.03234».ThetaFourthMomentReciprocalPrefixes
#print axioms Arxiv.«2501.03234».ThetaFourthMomentReciprocalPrefixes.original
