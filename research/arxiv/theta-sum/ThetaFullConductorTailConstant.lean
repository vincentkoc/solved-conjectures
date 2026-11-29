import ThetaConductorModelMean
import ThetaConductorFibers
import ThetaFullVarianceTail
import ThetaLogTailWindow

/-! The full primitive cutoff of the original prime sample variance has an exact leading constant. -/
namespace Arxiv.«2501.03234».ThetaFullConductorTailConstant
open Finset Filter Topology Real ThetaAllConductorEnergy ThetaFullVarianceTail ThetaSpectralVariance
open ThetaConductorFibers ThetaConductorTailMeanTransfer ThetaConductorModelMean ThetaLogTailWindow
open ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
noncomputable section

theorem exact (hs : Summable Mode.mass) {Y : ℕ} (hY : 1≤Y) :
    (∑' u : Mode,u.mass)-(∑ u∈through Y,u.mass)=total energy (Y+1) := by
  classical
  let f := fun u : Mode => if u∈through Y then u.mass else 0
  have h : HasSum f (∑ u∈through Y,u.mass) := by
    have e : (∑ u∈through Y,f u)=∑ u∈through Y,u.mass := sum_congr rfl (fun u hu => if_pos hu)
    rw [←e]
    exact hasSum_sum_of_ne_finset_zero (fun u hu => if_neg hu)
  let g := fun u : Mode => if Y<u.modulus then u.mass else 0
  have H : HasSum g ((∑' u : Mode,u.mass)-∑ u∈through Y,u.mass) := by
    apply (hs.hasSum.sub h).congr_fun
    intro u
    by_cases e : u.modulus≤Y
    · simp [g,f,mem_through,e,not_lt.mpr e]
    · simp [g,f,mem_through,e,lt_of_not_ge e]
  have G := (H.tsum_fiberwise Mode.modulus).tsum_eq
  rw [←G,total]
  apply tsum_congr
  intro q
  change (∑' u : Mode.modulus ⁻¹' ({q}:Set ℕ),g u.val)=cut energy (Y+1) q
  by_cases lt : Y<q
  · have hq : 1<q := hY.trans_lt lt
    rw [cut,if_pos (show Y+1≤q by omega),←show mass q=energy q by
      rw [ThetaConductorFibers.measure];by_cases ho : Odd q
      · simp [ho,hq]
      · simp [ho,ThetaConductorPowerLimits.even_zero ho]]
    rw [←fiber]
    apply tsum_congr
    intro u
    have eq : u.val.modulus=q := u.prop
    simp [g,eq,lt]
  · simp only [cut,if_neg (show ¬Y+1≤q by omega)]
    have V (u : Mode.modulus ⁻¹' ({q}:Set ℕ)) : g u.val=0 := by
      have eq : u.val.modulus=q := u.prop
      simp [g,eq,lt]
    simp only [V,tsum_zero]

theorem decay (hs : Summable Mode.mass) :
    Tendsto (fun Y : ℕ => (Y:ℝ)*((∑' u : Mode,u.mass)-∑ u∈through Y,u.mass)) atTop (𝓝 coefficient) := by
  have A := ThetaConductorModelMean.tail
  have H := A.2.sub small
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with Y hY
  have ss : Summable (fun i : ℕ => energy (i+Y)) := (summable_nat_add_iff Y).mpr A.1
  have e := ss.tsum_eq_zero_add
  change (∑' i : ℕ,energy (i+Y))=energy (0+Y)+∑' i : ℕ,energy ((i+1)+Y) at e
  have er : (∑' i : ℕ,energy (Y+i))=energy Y+total energy (Y+1) := by
    rw [shifted A.1];simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.zero_add,Nat.add_zero] using e
  change (Y:ℝ)*(∑' i : ℕ,energy (Y+i))-Y*energy Y=_
  rw [er,exact hs hY];ring

theorem original (hAP : ProgressionMangoldt) :
    ∃ V : ℝ,Tendsto (sampleVariance (fun p => (S p:ℝ)/p-log p/2)) atTop (𝓝 V) ∧
      Tendsto (fun Y : ℕ => (Y:ℝ)*(V-∑ u∈through Y,u.mass)) atTop (𝓝 coefficient) := by
  obtain ⟨hs,H⟩ := ThetaSpectralVariance.original_variance hAP
  exact ⟨_,H,decay hs⟩

#print axioms exact
#print axioms decay
#print axioms original
end
end Arxiv.«2501.03234».ThetaFullConductorTailConstant
