import ThetaHardyInnerSignWindow
import ThetaHardyPrimeSignModels
import ThetaHardySquareRootMass

/-! The two original signed subtotals have equal leading mass at every fixed square-root height on the prime filter. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeBalancedMass
open ThetaHardySignedTailMass ThetaHardyPrimeExceptionFilter ThetaHardyHeightScale ThetaHardyLargeRowMass
open ThetaHardySignedLabelWeight ThetaHardyAbsoluteTailMass ThetaPrimitiveLayerMass

theorem original {t : ℝ} (ht : 4<t) (neg : Bool) :
    Tendsto (fun p : ℕ => part p (t*√(p:ℝ)) neg/(log p)^2) primes (𝓝 (1/(8*π^2))) := by
  let H p := cap p (t+8)
  let lower (s : Bool) (p : ℕ) := (mass (indicator p s) (H p)-allowance p (H p))/(log p)^2
  let total (p : ℕ) := subtotal p (t*√(p:ℝ))/(log p)^2
  have ht' : 0<t+8 := by linarith
  have E := (ThetaHardyModelScales.rates top ht').2.2
  have L (s : Bool) : Tendsto (lower s) primes (𝓝 (1/(8*π^2))) := by
    have w := ((ThetaHardyPrimeSignModels.models (show 1≤t+8 by linarith) s).2).sub E
    rw [sub_zero] at w
    exact w.congr (fun _ => (sub_div ..).symm)
  have T : Tendsto total primes (𝓝 (1/(4*π^2))) := ThetaHardySquareRootMass.original odd top ht
  have U := T.sub (L (!neg))
  rw [show 1/(4*π^2)-1/(8*π^2)=1/(8*π^2) by ring] at U
  have ⟨G,_,_⟩ := caps top ht' 0
  simp only [Nat.add_zero] at G
  have bound (s : Bool) : ∀ᶠ p in primes,lower s p≤part p (t*√(p:ℝ)) s/(log p)^2 := by
    filter_upwards [odd,G.eventually_gt_atTop 0] with p pr pos
    let : Fact p.Prime := ⟨pr.1⟩
    exact div_le_div_of_nonneg_right (ThetaHardyInnerSignWindow.inside pr.2 ht (H p) rfl pos s) (sq_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (L neg) U (bound neg)
  filter_upwards [bound (!neg)] with p b
  have eq := both p (mul_nonneg (show 0≤t by linarith) (sqrt_nonneg (p:ℝ))) neg
  change _≤total p-lower (!neg) p
  unfold total
  rw [←eq,add_div]
  linarith only [b]

end Arxiv.«2501.03234».ThetaHardyPrimeBalancedMass
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeBalancedMass.original
