import Green51CentralMultiplicityPlateau
import Green51ReflectedMultiplicitySteps

/-! # The first positive universal hyperplane threshold is two -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Module
open scoped Classical
namespace Green51AffineMultiplicity

theorem last_zero_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2^n) :
    capacity n k 1 = 0 ↔ 2*k + 2^(n%2)*((2*(n/2)).choose (n/2)) ≤ 2^n := by
  by_cases low : 2*k ≤ 2^n
  · have e := layer_plateau (k:=2^n-k) hn (Nat.sub_le ..) (by omega)
    have r := reflection_identity (b:=1) hk
    omega
  · have e := complementary_capacity (b:=1) hk (by omega)
    omega

theorem first_nonzero {n k : ℕ} (hn : 2 ≤ n) (hk : k < 2^n)
    (left : 2*k+2^(n%2)*((2*(n/2)).choose (n/2)) ≤ 2^n)
    (right : 2^n < 2*(k+1)+2^(n%2)*((2*(n/2)).choose (n/2))) :
    capacity n (k+1) 1 = 2 := by
  have a := (last_zero_iff hn hk.le).mpr left
  have nz : capacity n (k+1) 1 ≠ 0 := mt (last_zero_iff (k:=k+1) hn hk).mp right.not_ge
  have step := step_zero_or_two (b:=1) hk (by omega)
  omega

theorem reflected_first {n k : ℕ} (hn : 2 ≤ n) (hk : k < 2^n)
    (left : 2*k+2^(n%2)*((2*(n/2)).choose (n/2)) ≤ 2^n)
    (right : 2^n < 2*(k+1)+2^(n%2)*((2*(n/2)).choose (n/2))) :
    capacity n (2^n-(k+1)) 1+2*k = 2^n := by
  have e := first_nonzero hn hk left right
  have r := reflection_identity (k:=k+1) (b:=1) hk
  omega

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.last_zero_iff
#print axioms Green51AffineMultiplicity.first_nonzero
#print axioms Green51AffineMultiplicity.reflected_first
