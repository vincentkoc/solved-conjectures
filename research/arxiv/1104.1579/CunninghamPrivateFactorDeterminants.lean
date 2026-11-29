import FormalConjectures.Arxiv.«1104.1579».CunninghamChain

/-! A prime above the determinants of the selected Cunningham forms is
exclusive to a single positive site, even when both signs are selected. -/
namespace CunninghamChain.PrivateFactors

def intercept (first : Bool) (a : ℤ) : ℤ := if first then a-1 else 1-a

def determinant (b c : Bool) (a e : ℤ) := a*intercept c e-e*intercept b a

private theorem intercept_abs {a : ℤ} (ha : 1≤a) (b : Bool) : |intercept b a|≤a := by
  cases b <;> simp [intercept,abs_le] <;> omega

theorem determinant_abs (b c : Bool) {a e : ℤ} (ha : 1≤a) (he : 1≤e) :
    |determinant b c a e|≤2*a*e := by
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (by omega : 0<a),abs_of_pos (by omega : 0<e)]
  have h := mul_le_mul_of_nonneg_left (intercept_abs he c) (by omega : 0≤a)
  have k := mul_le_mul_of_nonneg_left (intercept_abs ha b) (by omega : 0≤e)
  linarith

theorem determinant_ne (b c : Bool) {a e : ℤ} (ha : 1<a) (he : 1<e)
    (apart : b=c → a≠e) : determinant b c a e≠0 := by
  have h₁ := mul_pos (by omega : 0<a) (by omega : 0<e-1)
  have h₂ := mul_pos (by omega : 0<e) (by omega : 0<a-1)
  cases b <;> cases c <;> simp_all [determinant,intercept] <;> intro h <;> first | (apply apart; nlinarith) | nlinarith

theorem common_dvd_determinant (b c : Bool) (a e x q : ℤ)
    (hb : q∣a*x+intercept b a) (hc : q∣e*x+intercept c e) :
    q∣determinant b c a e := by
  have h := dvd_sub (dvd_mul_of_dvd_right hc a) (dvd_mul_of_dvd_right hb e)
  have eq : determinant b c a e = a*(e*x+intercept c e)-e*(a*x+intercept b a) := by unfold determinant; ring
  rw [eq]
  exact h

#print axioms determinant_abs
#print axioms determinant_ne
#print axioms common_dvd_determinant
end CunninghamChain.PrivateFactors
