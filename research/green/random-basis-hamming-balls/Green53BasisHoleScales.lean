import Mathlib

/-! # Simultaneous radius, dimension and short-relation parameters in every large dimension -/

open scoped Pointwise

namespace Green53BasisHoles

def hole_scale (K s : ℕ) := 8*(s+1)*(8*K+1)+16

theorem parameters (K n s : ℕ) (Q : ℕ) (scale : Q=hole_scale K s)
    (large : 2*(K+1)*(Q*Q) ≤ n) :
    ∃ m b : ℕ, 8*(Q*m) ≤ n ∧ n ≤ Q*(Q*m) ∧ n/Q ≤ Q*m ∧
      b+K+1 ≤ m ∧ K*(8*(Q*m))+b ≤ n ∧ 4*(s*((8*K+1)*(Q*m))) ≤ n ∧
      n ≤ 2*(Q*Q)*b := by
  have q : 16 ≤ Q := by rw [scale,hole_scale]; omega
  have qq : 0<Q*Q := by positivity
  let m := n/(Q*Q)+1
  let b := m-(K+1)
  have dm : 2*(K+1) ≤ n/(Q*Q) := (Nat.le_div_iff_mul_le qq).mpr large
  have hq : Q*Q≤n := by nlinarith [Nat.zero_le (K*(Q*Q))]
  have up := Nat.div_mul_le_self n (Q*Q)
  have lo := (Nat.div_lt_iff_lt_mul qq).mp (Nat.lt_succ_self (n/(Q*Q)))
  have high : Q*(Q*m) ≤ 2*n := by dsimp [m]; nlinarith
  have low : n ≤ Q*(Q*m) := by dsimp [m]; nlinarith
  have part (c : ℕ) (hc : 2*c≤Q) : c*(Q*m) ≤ n := by
    have z := Nat.mul_le_mul_right (Q*m) hc
    nlinarith
  have first := part 8 (by omega)
  have fifth := part (8*K+1) (by rw [scale,hole_scale]; nlinarith [Nat.zero_le (s*K)])
  have sixth := part (4*s*(8*K+1)) (by rw [scale,hole_scale]; nlinarith)
  have margin : n/Q ≤ Q*m := by
    apply Nat.le_of_mul_le_mul_left (c:=Q) _ (by omega)
    exact (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n Q : Q*(n/Q) ≤ n).trans low
  have mb : m ≤ 2*b := by dsimp [b,m]; omega
  have bsmall : b ≤ m := Nat.sub_le _ _
  have one : m ≤ Q*m := by simpa using Nat.mul_le_mul_right m (show 1≤Q by omega)
  refine ⟨m,b,first,low,margin,?_,?_,?_,?_⟩
  · dsimp [m,b]; omega
  · nlinarith
  · nlinarith
  · have z := Nat.mul_le_mul_left (Q*Q) mb
    nlinarith

end Green53BasisHoles

#print axioms Green53BasisHoles.hole_scale
#print axioms Green53BasisHoles.parameters
