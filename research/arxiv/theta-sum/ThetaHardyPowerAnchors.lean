import ThetaPoweredHardyBias
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-! The unit-denominator contribution has only a simple pole at degree one. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyPowerAnchors
open ThetaPoweredHardyBias ThetaSignedExtremeSpectrum ThetaPrimitiveHardyInjection ThetaHardyExtremeCutoff

lemma partial_bound {H : ℕ} (hH : 0<H) {d : ℝ} (hd : 0<d) :
    ∑ u ∈ Icc 1 H, (u : ℝ)^(-(1+d)) ≤ 1+1/d := by
  let f (x : ℝ) := x^(-(1+d))
  have ha : AntitoneOn f (Set.Icc (1:ℝ) H) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (by linarith only [hx.1]) hxy (by linarith)
  have hi := @AntitoneOn.sum_le_integral_Ico 1 H f hH (by simpa using ha)
  have hv : ∫ x in (1:ℝ)..H, f x = (1-(H : ℝ)^(-d))/d := by
    unfold f
    rw [integral_rpow (Or.inr ⟨by linarith,?_⟩),show -(1+d)+1= -d by ring,one_rpow]
    · ring
    · rw [Set.uIcc_of_le (by exact_mod_cast hH : (1:ℝ)≤H)]
      simp
  change ∑ u ∈ Icc 1 H, f u ≤ _
  rw [← sum_erase_add (Icc 1 H) _ (left_mem_Icc.mpr hH)]
  have hone : f 1=1 := one_rpow _
  rw [Nat.cast_one,hone,Icc_erase_left]
  have hshift : (∑ i ∈ Ioc 1 H, f i) = ∑ i ∈ Ico 1 H, f (i+1 : ℕ) := by
    rw [sum_Ico_add' (fun n : ℕ => f n) 1 H (c:=1)]
    rfl
  rw [hshift]
  rw [Nat.cast_one,hv] at hi
  have hpos := rpow_nonneg (Nat.cast_nonneg H) (-d)
  have hfrac := div_le_div_of_nonneg_right (by linarith only [hpos] : 1-(H : ℝ)^(-d)≤1) hd.le
  linarith only [hi,hfrac]

theorem simple_pole {H : ℕ} (hH : 0<H) {d : ℝ} (hd : 0<d) :
    anchor H d ≤ 1+1/d := by
  let A := (labels H).filter (fun z => z.2=1)
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1) (A : Set (ℕ × ℕ)) := by
    intro z hz z' hz' he
    exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
  have hs : A.image Prod.fst ⊆ Icc 1 H := by
    intro n hn
    obtain ⟨⟨u,b⟩,hz,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr (spec.mp (mem_filter.mp hz).1).1
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => (u : ℝ)^(-(1+d))) hs
    (fun u _ _ => rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sum_image hi] at h
  apply le_trans _ (h.trans (partial_bound hH hd))
  apply sum_le_sum
  rintro ⟨u,b⟩ hz
  have hb : b=1 := (mem_filter.mp hz).2
  rw [rpow_neg (Nat.cast_nonneg u)]
  simp [weight,hb,one_div,inv_rpow (Nat.cast_nonneg u)]

#print axioms partial_bound
#print axioms simple_pole
end Arxiv.«2501.03234».ThetaHardyPowerAnchors
