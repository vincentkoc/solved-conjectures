import ThetaHardyEndpointIdentification
import ThetaHardyPowerPrimeLaw

/-! The Mellin approximation and the original theta residual use the same prime sample. -/
noncomputable section
open Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointPaired
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaHardyEndpointDenominators
open ThetaHardyEndpointIdentification ThetaHardyEndpointWeights ThetaHardyAbelBoundary
open ThetaPrimeLaw ThetaProfiniteUnits ThetaPeriodMeans ThetaHardyPowerReflection
open ThetaSignedHardyPower ThetaHardyPowerPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans

lemma subtract {f g : ℕ → ℝ} {F G D : ThetaProfiniteUnits.G →₁[haar] ℝ} (hf : Represents f F)
    (hg : Represents g G) (c : ℝ) (he : ∀ᵐ x ∂haar,D x=F x-G x-c) :
    Represents (fun p => f p-g p-c) D := by
  intro ε hε
  obtain ⟨T,a,pa,ha,Ha⟩ := hf (ε/2) (half_pos hε)
  obtain ⟨U,b,pb,hb,Hb⟩ := hg (ε/2) (half_pos hε)
  let J := max T U
  let h (n : ℕ) := a n-b n-c
  have hp : OnMod J.factorial h := fun n => by
    unfold h
    rw [onMod_lift (Nat.factorial_dvd_factorial (le_max_left T U)) pa n,
      onMod_lift (Nat.factorial_dvd_factorial (le_max_right T U)) pb n]
  have delta (a b x y : ℝ) : |a-b-c-(x-y-c)| ≤ |a-x|+|b-y| := by
    rw [show a-b-c-(x-y-c)=(a-x)-(b-y) by ring]
    exact abs_sub ..
  refine ⟨J,h,hp,?_,?_⟩
  · filter_upwards [ha,hb] with X hx hy
    have L := mean_mono (fun p => delta (f p) (g p) (a p) (b p)) X
    rw [mean_add] at L
    linarith only [hx,hy,L]
  · let A := fun x => |F x-ThetaProfiniteUnits.cylinder T a x|
    let B := fun x => |G x-ThetaProfiniteUnits.cylinder U b x|
    have ia : Integrable A haar := ((L1.integrable_coeFn F).sub
      ((continuous_cylinder T a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
    have ib : Integrable B haar := ((L1.integrable_coeFn G).sub
      ((continuous_cylinder U b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
    have M : (∫ x, |D x-ThetaProfiniteUnits.cylinder J h x| ∂haar) ≤ ∫ x, A x+B x ∂haar := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (ia.add ib)
      filter_upwards [he] with x hx
      rw [hx]
      change _ ≤ |F x-ThetaProfiniteUnits.cylinder T a x|+|G x-ThetaProfiniteUnits.cylinder U b x|
      rw [cylinder_lift (le_max_left T U) pa,cylinder_lift (le_max_right T U) pb]
      exact delta _ _ _ _
    rw [integral_add ia ib] at M
    linarith only [M,Ha,Hb]

def error (d : ℝ) (p : ℕ) := moment p d-original p-center d
def gap {d : ℝ} (hd : 0 < d) : H := markL2 hd-endpoint

theorem represents {d : ℝ} (hd : 0 < d) : Represents (error d) (asL1 (gap hd)) := by
  apply subtract (ThetaHardyPowerPrimeLaw.represents hd) ThetaHardyEndpointIdentification.represents (center d)
  filter_upwards [asL1_ae (gap hd),Lp.coeFn_sub (markL2 hd) endpoint,coe_mark hd,asL1_ae endpoint,
    (markIntegrable hd).coeFn_toL1] with x hg he hm hx hF
  change markL1 hd x=ThetaHardyPowerFunction.mark d x at hF
  rw [hg,show gap hd x=markL2 hd x-endpoint x from he,hm,hx,hF]
  unfold centered
  ring

theorem absolute (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0 < d) :
    Tendsto (primeMean (fun p => |error d p|)) atTop (𝓝 (∫ x,|gap hd x| ∂haar)) := by
  have h := prime_mean_lipschitz hAP (represents hd) (φ:=fun y : ℝ => ‖y‖) lipschitzWith_one_norm
  have eq : (∫ x, |asL1 (gap hd) x| ∂haar)=∫ x, |gap hd x| ∂haar := by
    apply integral_congr_ae
    filter_upwards [asL1_ae (gap hd)] with x hx
    rw [hx]
  simpa only [Real.norm_eq_abs,eq] using h

#print axioms represents
#print axioms absolute
end Arxiv.«2501.03234».ThetaHardyEndpointPaired
