import Erdos478PowerGridScale

/-! Calibrate polynomial coefficient height, relation dimension and the size of the grid with integer exponents. -/
namespace Erdos478.PolynomialErasures
noncomputable section

theorem calibrated_exponents {d m a h : ℕ} (height : a*(d+1)*(m+1)<h) (R : ℕ) :
    ∃ q s u : ℕ,0<q ∧ 0<s ∧ h*u=q*a ∧ u*(d+1)+(s+1)+1≤q-1 ∧
      R≤s ∧ q*m+1≤(s-R)*(m+1) := by
  let M := R+4
  let q := h*(m+1)*M
  let u := a*(m+1)*M
  let e := h*M*m+1
  let s := R+e
  have hp : 0<h := by omega
  have diff := Nat.mul_le_mul_right M (show a*(d+1)*(m+1)+1≤h by omega)
  refine ⟨q,s,u,by dsimp [q,M];positivity,by dsimp [s,e];omega,by dsimp [u,q];ring,?_,by dsimp [s];omega,?_⟩
  · have ub : u*(d+1)+(s+1)+1+1≤q := by
      dsimp only [q,s,u,e]
      dsimp only [M] at diff ⊢
      nlinarith only [diff]
    omega
  · rw [show s-R=e by dsimp [s];omega]
    dsimp [q,e]
    nlinarith only [Nat.zero_le m]

theorem calibrated_grid_fits {K m p B n q s : ℕ} (bp : 0<B) (sp : 0<s)
    (dim : K^4+1≤s) (gap : q*m+1≤(s-(K^4+1))*(m+1)) (root : p≤B^q)
    (high : ((s+1)^(K^4+1)*K^2)^(m+1)≤B) (size : n^(m+1)≤p^m) :
    (s*B+1)^(K^4+1)*(K^2*n)<(B+1)^s := by
  let R := K^4+1
  let C := (s+1)^R*K^2
  let e := s-R
  have cap : C*n≤B^e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (Nat.zero_le _)
    calc
      _=C^(m+1)*n^(m+1) := mul_pow ..
      _≤B*(B^q)^m := Nat.mul_le_mul high (size.trans (Nat.pow_le_pow_left root _))
      _=B^(q*m+1) := by rw [pow_succ',pow_mul]
      _≤B^(e*(m+1)) := Nat.pow_le_pow_right bp gap
      _=(B^e)^(m+1) := pow_mul ..
  have grow : (s*B+1)^R≤((s+1)*B)^R := Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) _
  calc
    _≤((s+1)*B)^R*(K^2*n) := Nat.mul_le_mul_right _ grow
    _=B^R*(C*n) := by dsimp [C];rw [mul_pow];ring
    _≤B^R*B^e := Nat.mul_le_mul_left _ cap
    _=B^s := by rw [←pow_add];congr 1;dsimp [e,R];omega
    _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) sp.ne'

#print axioms calibrated_exponents
#print axioms calibrated_grid_fits
end
end Erdos478.PolynomialErasures
