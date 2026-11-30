import Erdos478PolynomialGridCalibration

/-! One row length works simultaneously for every permitted support size, with the carrier exponent calibrated to the actual support. -/
namespace Erdos478.SparseCoordinates
noncomputable section

theorem simultaneous_grid_exponents (R d m : ℕ) : ∃ s : ℕ,0<s ∧ R≤s ∧
    ∀ t≤d,(t*s+2)*m+1≤(s-R)*(t*m+1) := by
  let e := R*(d*m)+2*m+1
  refine ⟨R+e,by dsimp [e];omega,by omega,?_⟩
  intro t h
  rw [show R+e-R=e by omega]
  have mono := Nat.mul_le_mul_left R (Nat.mul_le_mul_right m h)
  calc
    _=R*(t*m)+e*(t*m)+2*m+1 := by ring
    _≤R*(d*m)+e*(t*m)+2*m+1 := by omega
    _=e*(t*m+1) := by dsimp [e];ring

theorem ratio_grid_fits {K m h p B n q s : ℕ} (bp : 0<B) (sp : 0<s)
    (dim : K^4+1≤s) (gap : q*m+1≤(s-(K^4+1))*(h+1)) (root : p≤B^q)
    (high : ((s+1)^(K^4+1)*K^2)^(h+1)≤B) (size : n^(h+1)≤p^m) :
    (s*B+1)^(K^4+1)*(K^2*n)<(B+1)^s := by
  let R := K^4+1
  let C := (s+1)^R*K^2
  let e := s-R
  have cap : C*n≤B^e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero h) (Nat.zero_le _)
    calc
      _=C^(h+1)*n^(h+1) := mul_pow ..
      _≤B*(B^q)^m := Nat.mul_le_mul high (size.trans (Nat.pow_le_pow_left root _))
      _=B^(q*m+1) := by rw [pow_succ',pow_mul]
      _≤B^(e*(h+1)) := Nat.pow_le_pow_right bp gap
      _=(B^e)^(h+1) := pow_mul ..
  have grow : (s*B+1)^R≤((s+1)*B)^R := Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) _
  calc
    _≤((s+1)*B)^R*(K^2*n) := Nat.mul_le_mul_right _ grow
    _=B^R*(C*n) := by dsimp [C];rw [mul_pow];ring
    _≤B^R*B^e := Nat.mul_le_mul_left _ cap
    _=B^s := by rw [←pow_add];congr 1;dsimp [e,R];omega
    _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) sp.ne'

#print axioms simultaneous_grid_exponents
#print axioms ratio_grid_fits
end
end Erdos478.SparseCoordinates
