import Erdos44SidonBlockExtension

/-! Quantitative loss and endpoint estimates for a nearly square cyclic seed. -/

open Finset Erdos44SidonBlockExtension

namespace Erdos44CyclicSeedPacking

def scale (m : ℕ) := 65536*(m+1)

theorem window {K Q : ℕ} (hk : 0 < K) (hq : K ≤ Q) :
    K*(Q/K) ≤ Q ∧ Q ≤ 2*K*(Q/K) := by
  have lo := Nat.mul_div_le Q K
  have hi := Nat.lt_mul_div_succ Q hk
  have one : 1 ≤ Q/K := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hq)
  have step := Nat.mul_le_mul_left K one
  constructor
  · exact lo
  · nlinarith only [hi,step]

theorem collision_budget {s Q m K W e f : ℕ} (hs : 0 < s) (hk : 0 < K)
    (square : s^2 ≤ Q) (wl : K*W ≤ Q) (wu : Q ≤ 2*K*W)
    (edge : Q*e ≤ s*(6*W)) (bad : W*f ≤ m*e^3) : K^2*f ≤ 432*m*s := by
  have hq : 0 < Q := (pow_pos hs 2).trans_le square
  have edges : K*e ≤ 6*s := by
    apply Nat.le_of_mul_le_mul_left (c:=Q) _ hq
    calc
      Q*(K*e) = K*(Q*e) := by ring
      _ ≤ K*(s*(6*W)) := Nat.mul_le_mul_left K edge
      _ = 6*s*(K*W) := by ring
      _ ≤ 6*s*Q := Nat.mul_le_mul_left _ wl
      _ = Q*(6*s) := by ring
  apply Nat.le_of_mul_le_mul_left (c:=K) _ hk
  apply Nat.le_of_mul_le_mul_left (c:=s^2) _ (pow_pos hs 2)
  calc
    s^2*(K*(K^2*f)) ≤ (2*K*W)*(K*(K^2*f)) :=
      Nat.mul_le_mul_right _ (square.trans wu)
    _ = (2*K*K^3)*(W*f) := by ring
    _ ≤ (2*K*K^3)*(m*e^3) := Nat.mul_le_mul_left _ bad
    _ = (2*K*m)*(K*e)^3 := by ring
    _ ≤ (2*K*m)*(6*s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left edges 3)
    _ = s^2*(K*(432*m*s)) := by ring

theorem retained {s n m f : ℕ} (cost : s ≤ n+m^2+f)
    (collisions : (scale m)^2*f ≤ 432*m*s) (large : 128*scale m*m^2 ≤ s) :
    64*scale m*s ≤ 64*scale m*n+s := by
  let K := scale m
  have hk : 0 < K := by dsimp [K,scale];omega
  have factor : 128*432*m ≤ K := by dsimp [K,scale];omega
  have hf : 128*K*f ≤ s := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ hk
    calc
      K*(128*K*f) = 128*(K^2*f) := by ring
      _ ≤ 128*(432*m*s) := Nat.mul_le_mul_left _ collisions
      _ = (128*432*m)*s := by ring
      _ ≤ K*s := Nat.mul_le_mul_right _ factor
  change 128*K*m^2 ≤ s at large
  change 64*K*s ≤ 64*K*n+s
  nlinarith only [Nat.mul_le_mul_left (128*K) cost,large,hf]

end Erdos44CyclicSeedPacking
