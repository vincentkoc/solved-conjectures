import Mathlib.Tactic
import Mathlib.Data.Nat.Log

/-! # Affine dimension and entropy of the matching certificate -/

open scoped Pointwise

namespace Green51SparseFlatMatchings

def cut_dim (d : ℕ) := Nat.log 2 d + Nat.log 2 (Nat.log 2 d + 1) + 7

theorem cut_mono : Monotone cut_dim := by
  intro a b h
  have h₁ := Nat.log_mono_right (b:=2) h
  have h₂ := Nat.log_mono_right (b:=2) (Nat.add_le_add_right h₁ 1)
  unfold cut_dim
  omega

theorem quadratic_room {j : ℕ} (base : 28 ≤ j) : 48*(j+4)^2+1 ≤ 2^j := by
  induction j, base using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih,hj,Nat.zero_le ((j+1)^2)]

theorem log_room {j : ℕ} (base : 12 ≤ j) : 16*j+56 ≤ 2^j := by
  induction j, base using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    omega

theorem cutoff_parameters (m : ℕ) (large : 2^28 ≤ 2*m+6) :
    let d := 2*m+6
    let k := cut_dim d
    let t := 2^(k-1)
    2*t=2^k ∧ 4*k ≤ m+3 ∧ 3*(4*(k+3))^2+t+1 ≤ 2^k ∧ d*(k+1)+3 ≤ t := by
  let d := 2*m+6
  let L := Nat.log 2 d
  let J := Nat.log 2 (L+1)
  let j := L+J+6
  change 2*2^j=2^(j+1) ∧ 4*(j+1) ≤ m+3 ∧
    3*(4*(j+1+3))^2+2^j+1 ≤ 2^(j+1) ∧ d*(j+1+1)+3 ≤ 2^j
  have Lbig : 28≤L := Nat.le_log_of_pow_le (by decide) large
  have JL : J≤L := by have h := Nat.log_lt_self 2 (by omega : L+1≠0); dsimp [J];omega
  have jbig : 28≤j := by dsimp [j];omega
  have cap : 16*L+56 ≤ d := (log_room (by omega)).trans (Nat.pow_log_le_self 2 (show d≠0 by dsimp [d];omega))
  have scale : 4*(j+1) ≤ m+3 := by dsimp [j,d] at *;omega
  have quad := quadratic_room jbig
  have dp : d+1 ≤ 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) d
  have lp : L+1 ≤ 2^(J+1) := (Nat.lt_pow_succ_log_self (by decide) (L+1)).le
  have jup : j+1+1 ≤ 2*L+8 := by dsimp [j];omega
  have main : d*(j+1+1)+3 ≤ 16*(d+1)*(L+1) := by
    nlinarith only [Nat.mul_le_mul_left d jup,Nat.zero_le (d*L),Nat.zero_le d,Nat.zero_le L]
  refine ⟨by rw [pow_succ 2 j,Nat.mul_comm],scale,?_,main.trans ?_⟩
  · rw [pow_succ 2 j]
    nlinarith only [quad]
  · calc
      16*(d+1)*(L+1) ≤ 16*2^(L+1)*2^(J+1) := by gcongr
      _ = 2^j := by dsimp [j];simp only [pow_add];ring

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.cut_dim
#print axioms Green51SparseFlatMatchings.cut_mono
#print axioms Green51SparseFlatMatchings.quadratic_room
#print axioms Green51SparseFlatMatchings.log_room
#print axioms Green51SparseFlatMatchings.cutoff_parameters
