import Green53BasisHoleScales

/-! # Dimension and radius when the number of bases varies -/

open scoped Pointwise

namespace Green53GrowingBasisCovers

def growing_scale (K : ℕ) := 1024*(K+1)

theorem growing_parameters (K n L Q : ℕ) (scale : Q=growing_scale K)
    (logsize : K<2^L) (large : 2*(L+1)*(Q*Q)≤n) :
    ∃ m b : ℕ, 8*(Q*m)≤n ∧ n≤Q*(Q*m) ∧ n/Q≤Q*m ∧ K*2^b<2^m ∧
      K*(8*(Q*m))+b≤n ∧ 8*(K*(8*(Q*m)))≤n ∧
      16*((16*(K+1))*(Q*m))≤n ∧ n≤2*(Q*Q)*b := by
  have hq : 1024≤Q := by rw [scale,growing_scale]; omega
  have qq : 0<Q*Q := by positivity
  let m := n/(Q*Q)+1
  let b := (m+1)/2
  have dm : 2*(L+1)≤n/(Q*Q) := (Nat.le_div_iff_mul_le qq).mpr large
  have hq₂ : Q*Q≤n := by nlinarith [Nat.zero_le (L*(Q*Q))]
  have upper := Nat.div_mul_le_self n (Q*Q)
  have lower := (Nat.div_lt_iff_lt_mul qq).mp (Nat.lt_succ_self (n/(Q*Q)))
  have high : Q*(Q*m)≤2*n := by dsimp [m]; nlinarith
  have low : n≤Q*(Q*m) := by dsimp [m]; nlinarith
  have part (v : ℕ) (hv : 2*v≤Q) : v*(Q*m)≤n := by
    have h := Nat.mul_le_mul_right (Q*m) hv
    nlinarith
  have pin := part 8 (by omega)
  have core := part (64*K) (by rw [scale,growing_scale]; omega)
  have short := part (256*(K+1)) (by rw [scale,growing_scale,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
  have small : b≤Q*m := by
    have h : m≤Q*m := by simpa using Nat.mul_le_mul_right m (by omega : 1≤Q)
    dsimp [b]; omega
  have mb : L+b ≤ m ∧ m≤2*b := by dsimp [b,m]; omega
  have num : K*2^b<2^m := (Nat.mul_lt_mul_of_pos_right logsize (by positivity : 0<(2:ℕ)^b)).trans_le (by
    rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) mb.1)
  have margin : n/Q≤Q*m := by
    apply Nat.le_of_mul_le_mul_left (c:=Q) _ (by omega)
    exact (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n Q : Q*(n/Q)≤n).trans low
  refine ⟨m,b,pin,low,margin,num,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · have z := Nat.mul_le_mul_left (Q*Q) mb.2
    nlinarith

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.growing_scale
#print axioms Green53GrowingBasisCovers.growing_parameters
