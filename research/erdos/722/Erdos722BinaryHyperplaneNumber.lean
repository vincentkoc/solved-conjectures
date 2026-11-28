import Erdos722CountBinaryAffineFlats

/-! # The number of hyperplanes in the binary affine cube -/
namespace Erdos722.BinaryFlats
open FourPoint
noncomputable section

private theorem frame_double (m r : ℕ) :
    frameNumber (2*m) (r+1)=2^(r+1)*(2*m-1)*frameNumber m r := by
  induction r with
  | zero => simp [frameNumber];ring
  | succ r ih =>
    rw [frameNumber,ih,show 2^(r+1)=2*2^r by ring,←Nat.mul_sub,frameNumber]
    ring

theorem hyperplane_number (r : ℕ) : flatNumber (2^(r+1)) r=2*(2^(r+1)-1) := by
  let m := 2^r
  have mpos : 0<m := Nat.two_pow_pos _
  have step := frame_double m r
  rw [frameNumber,show 2^r=m from rfl,show 2*m-m=m by omega] at step
  have exp : 2^(r+1)=2*m := by dsimp [m];ring
  rw [exp] at step ⊢
  have numer : frameNumber (2*m) r=2*(2*m-1)*frameNumber m r := by
    apply Nat.eq_of_mul_eq_mul_right mpos
    calc
      _=2*m*(2*m-1)*frameNumber m r := step
      _=_ := by ring
  rw [flatNumber,numer,Nat.mul_div_cancel _ (frameNumber_pos (le_refl m))]

#print axioms hyperplane_number
end
end Erdos722.BinaryFlats
