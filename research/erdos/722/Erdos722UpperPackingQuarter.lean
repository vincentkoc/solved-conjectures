import Erdos722QuadraticUpperBall
import Erdos722TwoSidedExponentBudget

/-! The original tilted upper cutoff pays for a two-sided packing of the original size. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem upper_quarter {d k a : ℕ} (ha : 1≤a) (ak : a≤k) (fit : 16*2^k≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) (w : M.Word) :
    ((M.orbitBall (tiltedOverlap d k a) w).card:ℝ)≤Fintype.card M.Word/(4*(2:ℝ)^(16*a*d*(4^d)^2)) := by
  let q := 4^d
  have hk := ha.trans ak
  have pk : 0<2^k := pow_pos (by decide) _
  have hq : 64≤q := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 3≤d)
  let L := 32*a*d*q^2/k
  let z := 2^k-1
  let n := 16*a*d*q^2
  let fee := (4*d+1)*(q^2+1)+4*d+64*q^2*z
  have raw := quadratic_upper_ball hq M L z (θ:=tiltedOverlap d k a) (tilted_threshold hq M) w
  let cost := (q^2+1).factorial*(2*(5*(q^2/12)+1))*2^(64*q^2*z)
  have palette : 2*(5*(q^2/12)+1)≤2^(4*d) := by
    apply (square_colours q (by omega)).trans
    dsimp only [q];rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    apply le_of_eq;congr 1;ring
  have feeCap : cost≤2^fee := by
    dsimp only [fee,cost];rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (square_perm_cost d) palette)
  have room : 2+n+fee≤k*L := two_sided_exponent_room (by omega : 2≤q) ha hk fit
  have base : 1+z=2^k := by dsimp only [z];omega
  have paid : (4*2^n)*cost≤(1+z)^L := by
    rw [base,←pow_mul]
    apply (Nat.mul_le_mul_left _ feeCap).trans
    rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) room
  have raw' : (M.orbitBall (tiltedOverlap d k a) w).card*(1+z)^L≤Fintype.card M.Word*cost := by
    dsimp only [cost];exact_mod_cast raw
  have implied := (Nat.mul_le_mul_left (M.orbitBall (tiltedOverlap d k a) w).card paid).trans raw'
  rw [←Nat.mul_assoc] at implied
  have pos : 0<cost := by dsimp only [cost];positivity
  have result := Nat.le_of_mul_le_mul_right implied pos
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast result

#print axioms upper_quarter
end
end Erdos722.BlockRefinements