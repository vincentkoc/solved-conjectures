import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-! # Two-unit completions of a fixed first denominator for 5/n -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst

/-- Exact equation for the two remaining denominators after fixing the first. -/
theorem completion_equation {n x t y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (residue : 5*x=n+t) :
    ((5:ℚ)/n = 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ)) ↔ t*y*z=(n*x)*(y+z) := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have hx' : (x:ℚ) ≠ 0 := by positivity
  have hy' : (y:ℚ) ≠ 0 := by positivity
  have hz' : (z:ℚ) ≠ 0 := by positivity
  have rt : (5:ℚ)*x=n+t := by exact_mod_cast residue
  constructor
  · intro h
    field_simp at h
    have h' : (t:ℚ)*y*z=(n*x)*(y+z) := by
      linear_combination h - (y:ℚ)*z*rt
    exact_mod_cast h'
  · intro h
    have h' : (t:ℚ)*y*z=(n*x)*(y+z) := by exact_mod_cast h
    field_simp
    linear_combination h' + (y:ℚ)*z*rt

/-- The shifted denominators give a factor pair of the square of the residual denominator. -/
theorem square_parameters {A t y z : ℕ} (hA : 0 < A) (ht : 0 < t)
    (hy : 0 < y) (hz : 0 < z) :
    t*y*z=A*(y+z) ↔ ∃ d e : ℕ, d*e=A^2 ∧ t*y=A+d ∧ t*z=A+e := by
  constructor
  · intro h
    have ly : A < t*y := by
      by_contra! le
      have bad := Nat.mul_le_mul_right z le
      nlinarith [Nat.mul_pos hA hy]
    have lz : A < t*z := by
      by_contra! le
      have bad := Nat.mul_le_mul_right y le
      nlinarith [Nat.mul_pos hA hz]
    let d := t*y-A
    let e := t*z-A
    have a : t*y=A+d := by dsimp [d]; omega
    have b : t*z=A+e := by dsimp [e]; omega
    refine ⟨d,e,?_,a,b⟩
    have eq : (A+d)*(A+e)=t*(A*(y+z)) := by rw [←a,←b,←h];ring
    have eq' : t*(A*(y+z))=A*(A+d)+A*(A+e) := by rw [←a,←b]; ring
    nlinarith
  · rintro ⟨d,e,he,a,b⟩
    apply Nat.eq_of_mul_eq_mul_left ht
    calc
      t*(t*y*z) = (A+d)*(A+e) := by rw [←a,←b];ring
      _ = A*(A+d)+A*(A+e) := by nlinarith
      _ = t*(A*(y+z)) := by rw [←a,←b];ring

/-- A factor pair with the two divisibilities supplies the pinned decomposition predicate. -/
theorem original_of_parameters {n x t d e : ℕ} (hn : 0 < n) (hx : 0 < x) (ht : 0 < t)
    (residue : 5*x=n+t) (square : d*e=(n*x)^2)
    (dy : t ∣ n*x+d) (dz : t ∣ n*x+e) : HasSierpinskiDecomposition n := by
  obtain ⟨y,ay⟩ := dy
  obtain ⟨z,az⟩ := dz
  have hA := Nat.mul_pos hn hx
  have hy : 0 < y := by by_contra! h; simp [Nat.le_zero.mp h] at ay; omega
  have hz : 0 < z := by by_contra! h; simp [Nat.le_zero.mp h] at az; omega
  exact ⟨x,y,z,hx,hy,hz,(completion_equation hn hx hy hz residue).mpr
    ((square_parameters hA ht hy hz).mpr ⟨d,e,square,ay.symm,az.symm⟩)⟩

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.completion_equation
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.square_parameters
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.original_of_parameters
