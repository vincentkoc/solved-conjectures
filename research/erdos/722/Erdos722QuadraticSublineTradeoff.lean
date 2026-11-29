import Erdos722QuadraticTiltSelection

/-! # A size–overlap tradeoff for any quadratic five-point subline refinement -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem tilted_model_family (d k a : ℕ) (ha : 1≤a) (ak : a≤k) (fit : 16*2^k≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) :
    ∃ F,M.Separated (tiltedOverlap d k a) F ∧ 2^(16*a*d*(4^d)^2)≤F.card := by
  let q := 4^d
  let v := q^2+1
  have hk : 1≤k := ha.trans ak
  have one : 0<2^k := pow_pos (by decide) _
  have d5 : 5≤d := by omega
  have hq : 64≤q := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 3≤d)
  let L := (32*a*d*q^2)/k
  let z := 2^k-1
  have θ := tiltedOverlap_le_one d5 hk ak
  obtain ⟨F,sep,cost⟩ := quadratic_tilt_selection hq M L z θ (tilted_threshold hq M)
  have base : 1+z=2^k := by dsimp only [z];omega
  rw [base,←pow_mul] at cost
  have palette : 2*(5*(q^2/12)+1)≤2^(4*d) := by
    apply (square_colours q (by omega)).trans
    dsimp only [q]
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    apply le_of_eq;congr 1;ring
  let P := (4*d+1)*v
  let fee := P+4*d+64*q^2*z
  have paid : 2^(k*L)≤F.card*2^fee := by
    apply cost.trans
    dsimp only [fee]; rw [pow_add,pow_add]
    calc _ ≤ (F.card*2^P*2^(4*d))*2^(64*q^2*z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_left F.card (square_perm_cost d)) palette)
         _ = _ := by ring
  have room : 16*a*d*q^2+fee≤k*L := tilted_exponent_room (by omega) ha hk fit
  have lower := (Nat.pow_le_pow_right (by decide : 0<2) room).trans paid
  rw [pow_add] at lower
  exact ⟨F,sep,Nat.le_of_mul_le_mul_right lower (pow_pos (by decide : 0<2) _)⟩

#print axioms tilted_model_family
end
end Erdos722.BlockRefinements
