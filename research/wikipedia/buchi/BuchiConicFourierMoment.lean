import BuchiQuadraticFrequencyFibers
import ThetaKloostermanSliceMoment

/-! Along the Fourier frequencies of a nonsingular Büchi conic the fourth moment is at most (6p^3). -/

set_option pp.fullNames true

open Finset Arxiv.«2501.03234»
open ThetaReciprocalCutoff (kloosterman)
namespace Buchi.ConicWindow

variable {p : ℕ} [Fact p.Prime]

theorem diagonal_fourth {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ k ∈ univ.erase (0 : ZMod p), ‖kloosterman (k*a) (k*b)‖^4 ≤ 6*(p:ℝ)^3 := by
  classical
  let S := univ.erase (0 : ZMod p)
  let f (z : ZMod p) := ‖kloosterman z 1‖^4
  have at_k (k : ZMod p) (mem : k ∈ S) : kloosterman (k*a) (k*b) =
      kloosterman ((a*b)*k^2) 1 := by
    have nz : k*b ≠ 0 := mul_ne_zero (mem_erase.mp mem).1 hb
    let d := Units.mk0 (k*b) nz
    have eq := ThetaKloostermanSliceMoment.scale (k*a) 1 d
    simpa only [d,Units.val_mk0,one_mul,show (k*b)*(k*a)=(a*b)*k^2 by ring] using eq
  calc
    _ = ∑ k ∈ S, f ((a*b)*k^2) := sum_congr rfl (fun k hk => congrArg (fun z : ℂ => ‖z‖^4) (at_k k hk))
    _ ≤ 2 * ∑ z : ZMod p, f z := square_sample S (mul_ne_zero ha hb) f (fun z => by dsimp [f]; positivity)
    _ ≤ 6*(p:ℝ)^3 := by
      have h := ThetaKloostermanSliceMoment.original (p:=p) (b:=1) one_ne_zero
      dsimp only [f]
      linarith

theorem conic_fourier (a t : ZMod p) :
    ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (t * (point a u).1) =
      kloosterman (t*(-(2:ZMod p)⁻¹)) (t*(a/2)) := by
  unfold kloosterman
  apply sum_congr rfl
  intro u _
  congr 1
  dsimp [point]
  rw [Units.val_inv_eq_inv_val]
  ring_nf

#print axioms Buchi.ConicWindow.diagonal_fourth
#print axioms Buchi.ConicWindow.conic_fourier

end Buchi.ConicWindow
