import BuchiDifferenceWindow

/-! Fourth-power discrepancy for the projection of a conic into a translated difference window. -/

set_option pp.fullNames true

open Finset
open Arxiv.«2501.03234».ThetaFourier (amp)
open Arxiv.«2501.03234».ThetaReciprocalCutoff (kloosterman)
namespace Buchi.ConicWindow

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Fintype U]

theorem discrepancy (f : U → ZMod p) (I : Finset (ZMod p)) (t : ZMod p) :
    |(p : ℝ) * incidence f I t - (Fintype.card U : ℝ)*I.card^2| ≤
      ∑ k ∈ univ.erase (0 : ZMod p), ‖amp I k‖^2 * ‖spectrum f k‖ := by
  let E := (p : ℂ)*incidence f I t - (Fintype.card U : ℂ)*I.card^2
  have eq : E = ∑ k ∈ univ.erase (0 : ZMod p),
      ZMod.stdAddChar (-t*k) * ((‖amp I k‖^2 : ℝ):ℂ) * spectrum f k := by
    dsimp only [E]
    rw [window_expansion, ←sum_erase_add _ _ (mem_univ (0:ZMod p))]
    simp [spectrum,amp,mul_comm]
  have norm_eq : ‖E‖ = |(p:ℝ)*incidence f I t - (Fintype.card U:ℝ)*I.card^2| := by
    suffices h : E = (((p:ℝ)*incidence f I t - (Fintype.card U:ℝ)*I.card^2 : ℝ):ℂ) by
      rw [h,Complex.norm_real,Real.norm_eq_abs]
    simp [E]
  rw [←norm_eq,eq]
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro k _
  simp

theorem conic_discrepancy {a : ZMod p} (nz : a ≠ 0) (odd : (2:ZMod p) ≠ 0)
    (I : Finset (ZMod p)) (t : ZMod p) :
    ((p : ℝ)*incidence (fun u => (point a u).1) I t -
      (Fintype.card (ZMod p)ˣ : ℝ)*I.card^2)^4 ≤ 6*(p:ℝ)^6*(I.card:ℝ)^5 := by
  let S := univ.erase (0:ZMod p)
  let f (u : (ZMod p)ˣ) := (point a u).1
  let w (k : ZMod p) := ‖amp I k‖^2
  let v (k : ZMod p) := ‖spectrum f k‖
  have disc := discrepancy f I t
  change _ ≤ ∑ k ∈ S, w k*v k at disc
  have mass : (∑ k ∈ S, w k) ≤ (p:ℝ)*I.card := by
    rw [←window_mass I]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hw (k : ZMod p) : 0 ≤ w k := sq_nonneg _
  have moment : (∑ k ∈ S, v k^4) ≤ 6*(p:ℝ)^3 := by
    dsimp only [S,v,spectrum,f]
    simp_rw [mul_comm (a := (point a _).1), conic_fourier]
    exact diagonal_fourth (neg_ne_zero.mpr (inv_ne_zero odd)) (div_ne_zero nz odd)
  have H := weighted_fourth S w v hw ((I.card:ℝ)^2) (fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (window_bound I k) 2)
  have fourth := pow_le_pow_left₀ (abs_nonneg _) disc 4
  rw [show ∀ z : ℝ, |z|^4=z^4 by intro z; rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at fourth
  apply fourth.trans (H.trans ?_)
  calc
    _ ≤ ((p:ℝ)*I.card)^3 * (I.card:ℝ)^2 * (6*(p:ℝ)^3) := by
      gcongr
    _ = _ := by ring

#print axioms Buchi.ConicWindow.discrepancy
#print axioms Buchi.ConicWindow.conic_discrepancy

end Buchi.ConicWindow
