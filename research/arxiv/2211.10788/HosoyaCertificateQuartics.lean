import Mathlib

/-! The four Cassini forms at a half index have the same nonsquare discriminant. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

def leading (fibFactor : Bool) : ℤ := if fibFactor then 1 else -5
def trailing (fibFactor : Bool) : ℤ := if fibFactor then -55 else 11
def middle (evenHalf : Bool) : ℤ := if evenHalf then -44 else 44

def obstruction (evenHalf fibFactor : Bool) (k d : ℤ) : ℤ :=
  leading fibFactor*k^4+middle evenHalf*k^2*d^2+trailing fibFactor*d^4

theorem discriminant (evenHalf fibFactor : Bool) :
    middle evenHalf^2-4*leading fibFactor*trailing fibFactor=2156 := by
  cases evenHalf <;> cases fibFactor <;> decide

theorem obstruction_ne_zero (evenHalf fibFactor : Bool) {k d : ℤ} (dn : d≠0) :
    obstruction evenHalf fibFactor k d≠0 := by
  intro zero
  let A := leading fibFactor
  let B := middle evenHalf
  let C := trailing fibFactor
  change A*k^4+B*k^2*d^2+C*d^4=0 at zero
  have disc : B^2-4*A*C=2156 := discriminant evenHalf fibFactor
  have eq : (2*A*k^2+B*d^2)^2=2156*d^4 := by
    linear_combination 4*A*zero + d^4*disc
  have rat : ((2*A*k^2+B*d^2:ℤ):ℚ)^2=2156*(d:ℚ)^4 := by exact_mod_cast eq
  have h : IsSquare (2156:ℚ) := by
    refine ⟨((2*A*k^2+B*d^2:ℤ):ℚ)/(d:ℚ)^2,?_⟩
    have dd : (d:ℚ)≠0 := by exact_mod_cast dn
    field_simp
    linear_combination -rat
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare ((2156:ℕ):ℚ) from h)
  by_cases small : z≤46
  · nlinarith only [hz,Nat.mul_self_le_mul_self small]
  · nlinarith only [hz,Nat.mul_self_le_mul_self (show 47≤z by omega)]

theorem obstruction_bound (evenHalf fibFactor : Bool) {k d : ℕ} (size : k≤4*d) :
    (obstruction evenHalf fibFactor k d).natAbs ≤ 2039*d^4 := by
  have x : (k:ℤ)≤4*d := by exact_mod_cast size
  have two := pow_le_pow_left₀ (Int.natCast_nonneg k) x 2
  have four := pow_le_pow_left₀ (Int.natCast_nonneg k) x 4
  have mix := mul_le_mul_of_nonneg_right two (sq_nonneg (d:ℤ))
  have lo : 0≤(k:ℤ)^2*(d:ℤ)^2 := by positivity
  have u : |obstruction evenHalf fibFactor k d|≤2039*(d:ℤ)^4 := by
    rw [abs_le]
    cases evenHalf <;> cases fibFactor <;> norm_num [obstruction,leading,middle,trailing] <;>
      constructor <;> nlinarith only [four,mix,lo,pow_nonneg (Int.natCast_nonneg d) 4,pow_nonneg (Int.natCast_nonneg k) 4]
  rw [←Int.natCast_natAbs] at u
  exact_mod_cast u

#print axioms obstruction_ne_zero
#print axioms obstruction_bound
end
end Arxiv.«2211.10788».HalfIndexOrder
