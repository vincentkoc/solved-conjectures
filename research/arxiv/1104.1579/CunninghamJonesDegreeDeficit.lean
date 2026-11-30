import Mathlib

/-! Optimizing the discrete determinant estimate at one quarter of the missing degree. -/
namespace CunninghamChain.JonesDiscriminant

theorem deficit_square {s d u : ℕ} (cert : ∀ k : ℕ, 0<k →
    k*s≤k*d+d+2*k^2+(d+k)*(Nat.log 2 (d+k)+Nat.log 2 u+2)) :
    (s-d)^2≤8*s*(Nat.log 2 s+Nat.log 2 u+3)+9 := by
  by_cases hd : s≤d
  · simp [Nat.sub_eq_zero_of_le hd]
  let g := s-d
  let k := (g+3)/4
  have gs : d+g=s := by dsimp [g];omega
  have kp : 0<k := by dsimp [k,g];omega
  have ks : d+k≤ s := by dsimp [k];omega
  have upper : g≤4*k := by dsimp [k];omega
  have lower : 4*k≤g+3 := by dsimp [k];omega
  let r := 4*k-g
  have re : 4*k=g+r := by dsimp [r];omega
  have r3 : r≤3 := by dsimp [r];omega
  have rr : r^2≤9 := Nat.pow_le_pow_left r3 2
  have h := cert k kp
  have mono := Nat.mul_le_mul ks (show Nat.log 2 (d+k)+Nat.log 2 u+2≤Nat.log 2 s+Nat.log 2 u+2 by
    have := Nat.log_mono_right (b:=2) ks; omega)
  have kg : k*g ≤ s+2*k^2+s*(Nat.log 2 s+Nat.log 2 u+2) := by
    rw [←gs,Nat.mul_add] at h
    nlinarith only [h,mono,gs,Nat.zero_le g]
  have ident : g^2+16*k^2=8*k*g+r^2 := by
    have e := congrArg (fun z : ℕ => z^2) re
    have f := congrArg (fun z : ℕ => z*g) re
    nlinarith only [e,f]
  change g^2 ≤ _
  nlinarith only [kg,ident,rr]

#print axioms deficit_square
end CunninghamChain.JonesDiscriminant
