import LittlewoodPellPrimeSeed
/-! The nearest-integer error of an affine quadratic surd at a positive Pell denominator. -/
noncomputable section
open Real Pell
namespace LittlewoodConjecture.QuadraticPell

def eigenvalue {d : ℤ} (a : Solution₁ d) : ℝ := (a.x:ℝ)+(a.y:ℝ)*Real.sqrt d

theorem eigenvalue_mul {d : ℤ} (hd : 0≤d) (a b : Solution₁ d) :
    eigenvalue (a*b)=eigenvalue a*eigenvalue b := by
  have rt := Real.sq_sqrt (by exact_mod_cast hd : (0:ℝ)≤d)
  simp only [eigenvalue,Solution₁.x_mul,Solution₁.y_mul,Int.cast_add,Int.cast_mul]
  linear_combination -(a.y:ℝ)*(b.y:ℝ)*rt

theorem eigenvalue_pow {d : ℤ} (hd : 0≤d) (a : Solution₁ d) (n : ℕ) :
    eigenvalue (a^n)=(eigenvalue a)^n := by
  induction n with
  | zero => simp [eigenvalue]
  | succ n ih => rw [pow_succ,pow_succ,eigenvalue_mul hd,ih]

theorem reciprocal_error {d : ℤ} (hd : 0<d) (a : Solution₁ d) (hx : 0<a.x) (hy : 0<a.y) :
    (a.x:ℝ)-(a.y:ℝ)*Real.sqrt d=1/eigenvalue a := by
  have r := Real.sq_sqrt (by exact_mod_cast hd.le : (0:ℝ)≤d)
  have norm : (a.x:ℝ)^2-(d:ℝ)*(a.y:ℝ)^2=1 := by exact_mod_cast a.prop
  have ep : 0<eigenvalue a := by unfold eigenvalue;positivity
  apply (eq_div_iff ep.ne').mpr
  unfold eigenvalue
  linear_combination norm-(a.y:ℝ)^2*r

def surd (A B : ℤ) (c : ℕ) (d : ℤ) : ℝ := ((A:ℝ)+(B:ℝ)*Real.sqrt d)/c

theorem archimedean_bound {d : ℤ} (hd : 0<d) (a : Solution₁ d) (hx : 0<a.x) (hy : 0<a.y)
    (A B : ℤ) {c : ℕ} (hc : 0<c) :
    let n := c*a.y.natAbs
    (n:ℝ)*distToNearestInt ((n:ℝ)*surd A B c d) ≤ (c:ℝ)*|(B:ℝ)| := by
  intro n
  let z := A*a.y+B*a.x
  have c0 : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
  have cast : (n:ℝ)=(c:ℝ)*a.y := by
    have y : (a.y.natAbs:ℤ)=a.y := Int.natAbs_of_nonneg hy.le
    have r := congrArg (fun z : ℤ => (z:ℝ)) y
    simp only [Int.cast_natCast] at r
    simpa only [n,Nat.cast_mul,r]
  have absEq : |(n:ℝ)*surd A B c d-(z:ℝ)|=|(B:ℝ)|/eigenvalue a := by
    have e : (n:ℝ)*surd A B c d-(z:ℝ) = -(B:ℝ)*((a.x:ℝ)-(a.y:ℝ)*Real.sqrt d) := by
      rw [cast]
      simp only [surd,z,Int.cast_add,Int.cast_mul]
      field_simp
      ring
    rw [e,abs_mul,abs_neg,reciprocal_error hd a hx hy,abs_of_pos (by unfold eigenvalue;positivity : 0<1/eigenvalue a)]
    ring
  have root : 1≤Real.sqrt (d:ℝ) := (Real.one_le_sqrt).mpr (by exact_mod_cast (by omega : (1:ℤ)≤d))
  have ya : (a.y:ℝ)≤eigenvalue a := by
    dsimp [eigenvalue]
    nlinarith only [mul_le_mul_of_nonneg_left root (by exact_mod_cast hy.le : (0:ℝ)≤a.y), (by exact_mod_cast hx : 0<(a.x:ℝ))]
  have ep : 0<eigenvalue a := lt_of_lt_of_le (by exact_mod_cast hy) ya
  have h : distToNearestInt ((n:ℝ)*surd A B c d)≤|(B:ℝ)|/eigenvalue a := absEq ▸ round_le _ z
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0≤(n:ℝ))).trans ?_
  rw [cast,←mul_div_assoc]
  apply (div_le_iff₀ ep).mpr
  nlinarith only [mul_le_mul_of_nonneg_left ya (mul_nonneg (Nat.cast_nonneg c) (abs_nonneg (B:ℝ)))]

#print axioms LittlewoodConjecture.QuadraticPell.eigenvalue_pow
#print axioms LittlewoodConjecture.QuadraticPell.reciprocal_error
#print axioms LittlewoodConjecture.QuadraticPell.archimedean_bound
end LittlewoodConjecture.QuadraticPell
