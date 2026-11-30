import Erdos478PolynomialGridCalibration

/-! At two independently chosen rows, carrier size exponent m/(2m+1) leaves a power saving. -/
namespace Erdos478.QuadraticPencils
noncomputable section

theorem pencil_grid_exponents (R m : ℕ) : ∃ s : ℕ,0<s ∧ R≤s ∧
    (2*s+2)*m+1 ≤ (s-R)*(2*m+1) := by
  let e := R*(2*m)+(2*m+1)
  let s := R+e
  refine ⟨s,by dsimp [s,e];omega,by dsimp [s];omega,?_⟩
  rw [show s-R=e by dsimp [s];omega]
  dsimp [s,e]
  nlinarith

theorem pencil_grid_fits {K m p B n q s : ℕ} (bp : 0<B) (sp : 0<s)
    (dim : K^4+1≤s) (gap : q*m+1≤(s-(K^4+1))*(2*m+1)) (root : p≤B^q)
    (high : ((s+1)^(K^4+1)*K^2)^(2*m+1)≤B) (size : n^(2*m+1)≤p^m) :
    (s*B+1)^(K^4+1)*(K^2*n)<(B+1)^s := by
  let R := K^4+1
  let C := (s+1)^R*K^2
  let e := s-R
  have cap : C*n≤B^e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero (2*m)) (Nat.zero_le _)
    calc
      _=C^(2*m+1)*n^(2*m+1) := mul_pow ..
      _≤B*(B^q)^m := Nat.mul_le_mul high (size.trans (Nat.pow_le_pow_left root _))
      _=B^(q*m+1) := by rw [pow_succ',pow_mul]
      _≤B^(e*(2*m+1)) := Nat.pow_le_pow_right bp gap
      _=(B^e)^(2*m+1) := pow_mul ..
  have grow : (s*B+1)^R≤((s+1)*B)^R := Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) _
  calc
    _≤((s+1)*B)^R*(K^2*n) := Nat.mul_le_mul_right _ grow
    _=B^R*(C*n) := by dsimp [C];rw [mul_pow];ring
    _≤B^R*B^e := Nat.mul_le_mul_left _ cap
    _=B^s := by rw [←pow_add];congr 1;dsimp [e,R];omega
    _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) sp.ne'

#print axioms pencil_grid_exponents
#print axioms pencil_grid_fits
end
end Erdos478.QuadraticPencils
