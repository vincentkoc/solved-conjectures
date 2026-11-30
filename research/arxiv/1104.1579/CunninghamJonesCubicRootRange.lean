import CunninghamJonesIteratedRootCongruence
import CunninghamJonesNegativeDigits

/-! Off the prescribed diagonal a rational root forces a nearly cubic parameter. -/
namespace CunninghamChain.JonesRootLifts

structure Extra (t j : ℕ) : Prop where
  parameter : 3≤t
  odd : Odd t
  degree : 2≤j
  offDiagonal : j≠t
  hit : hasRoot t j

theorem Extra.quadratic {t j : ℕ} (h : Extra t j) : j*(j+1)<t := by
  by_contra! bad
  obtain ⟨x,hx⟩ := h.hit
  exact h.offDiagonal ((jones_rational_root_iff t j h.parameter h.odd (by have := h.degree;omega)
    bad x).mp hx).2

theorem Extra.degree_odd {t j : ℕ} (h : Extra t j) : Odd j := by
  obtain ⟨x,hx⟩ := h.hit
  obtain ⟨_,_,_,_,ho,_,_⟩ := jones_rational_root_data _ t j h.parameter h.odd rfl
    (by have := h.degree;omega) x hx
  exact ho

theorem root_block_bound {t j n : ℕ} (h : Extra t j) (odd : Odd n) (nj : n≤j)
    (small : 8*(scale j)^n≤2^j) : j^2*(n+1)≤2*t := by
  obtain ⟨y,r⟩ := root_data h.parameter h.odd (by have := h.degree;omega) h.hit
  have size := (Nat.mul_le_mul_left j (Nat.succ_le_succ nj)).trans h.quadratic.le
  let B := 2^j
  have base : 4≤B := (Nat.pow_le_pow_right (by decide) h.degree : 2^2≤2^j)
  have digitsSmall (i : ℕ) (hi : i≤n) : 4*(iteratePoly j n).coeff i≤B := by
    have monot := Nat.pow_le_pow_right (by dsimp [scale];omega : 0<scale j) hi
    exact (Nat.mul_le_mul_left 4 (coefficient_bound j n i)).trans
      (by dsimp [B];nlinarith only [monot,small])
  have lift : (y:ℤ) ≡ digits (iteratePoly j n).coeff B (n+1) [ZMOD (B:ℤ)^(n+1)] := by
    apply Int.ModEq.trans _ (truncated_eval _ B _)
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using iterated_root r size
  have big := positive_lift_bound base odd (top_digit_positive j n) digitsSmall lift
  change (2^j)^(n+1)≤2*y at big
  rw [←pow_mul] at big
  let e := j*(n+1)
  have ep : 0<e := Nat.mul_pos (by have := h.degree;omega) (by omega)
  have dbl : 2^(e-1)*2=2^e := by rw [←pow_succ,Nat.sub_add_cancel ep]
  have part : 2^(e-1)≤2*y-1 := by change 2^e≤2*y at big;have := Nat.two_pow_pos (e-1);omega
  have power := (Nat.pow_le_pow_left part j).trans_lt r.growth
  rw [←pow_mul] at power
  have exponent := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp power
  have rem : e-1+1=e := Nat.sub_add_cancel ep
  have jt : j<t := by have := h.quadratic;nlinarith only [this,Nat.zero_le (j*j)]
  dsimp [e] at rem
  nlinarith only [congrArg (fun v : ℕ => v*j) rem,exponent,jt]

def bits (j : ℕ) := Nat.log 2 (scale j)+1

theorem cubic_root_range {t j : ℕ} (h : Extra t j) : j^3≤8*bits j*t := by
  let d := bits j
  have dp : 0<d := by simp [d,bits]
  by_cases large : 8*d≤j
  · let a := j/(4*d)
    let n := 2*a+1
    have unit : 0<4*d := by omega
    have lo : a*(4*d)≤j := Nat.div_mul_le_self ..
    have hi : j<(a+1)*(4*d) := (Nat.div_lt_iff_lt_mul unit).mp (by dsimp [a];omega)
    have room : 3+d*n≤j := by dsimp [n];nlinarith only [lo,large,dp]
    have nj : n≤j := by nlinarith only [room,Nat.mul_le_mul_right n dp]
    have base : scale j≤2^d := (Nat.lt_pow_succ_log_self (by decide) _).le
    have small : 8*(scale j)^n≤2^j := calc
      _ ≤ 2^3*(2^d)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base n)
      _ = 2^(3+d*n) := by rw [pow_add (2:ℕ) 3 (d*n),pow_mul (2:ℕ) d n]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) room
    have block := root_block_bound h (show Odd n from ⟨a,rfl⟩) nj small
    have rho : j≤2*d*(n+1) := by dsimp [n];nlinarith only [hi]
    change j^3≤8*d*t
    nlinarith only [Nat.mul_le_mul_left (j^2) rho,Nat.mul_le_mul_left (2*d) block,
      Nat.zero_le (d*t)]
  · have quad := h.quadratic
    have jj : j^2≤t := by nlinarith only [quad]
    change j^3≤8*d*t
    nlinarith only [Nat.mul_le_mul_left (j^2) (le_of_not_ge large),Nat.mul_le_mul_left (8*d) jj]

#print axioms root_block_bound
#print axioms cubic_root_range
end CunninghamChain.JonesRootLifts
