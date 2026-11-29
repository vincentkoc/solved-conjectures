import HosoyaIntegerPowerTests

/-! Integral roots and common divisors of local roots of a monic quadratic. -/
namespace Arxiv.«2211.10788».QuadraticIndex

/-- A common divisor of the two roots divides every root tested modulo its square. -/
theorem common_dvd_of_product {g n u v : ℤ} (gp : g ≠ 0) (du : g ∣ u) (dv : g ∣ v)
    (hit : g^2 ∣ (n-u)*(n-v)) : g ∣ n := by
  obtain ⟨a, rfl⟩ := du
  obtain ⟨b, rfl⟩ := dv
  obtain ⟨c, hc⟩ := hit
  have pos : 0 < Int.gcd n g := by
    by_contra! bad
    have hz : Int.gcd n g = 0 := by omega
    exact gp (by simpa [hz] using Int.gcd_dvd_right n g)
  obtain ⟨h, x, j, hp, cp, xn, jg⟩ := Int.exists_gcd_one' pos
  have scale : (h:ℤ)^2 ≠ 0 := by positivity
  have eq : (x-j*a)*(x-j*b) = j^2*c := by
    apply mul_left_cancel₀ scale
    rw [xn,jg] at hc
    linear_combination hc
  have sq : j ∣ x*x := ⟨x*(a+b)+j*(c-a*b), by linear_combination eq⟩
  have cop := (Int.isCoprime_iff_gcd_eq_one.mpr cp).symm
  have unit := cop.isUnit_of_dvd (cop.dvd_of_dvd_mul_left sq)
  rw [xn,jg]
  exact mul_dvd_mul_right (IsUnit.dvd unit) _

/-- A monic integral quadratic with a root in every residue ring has two
integral roots, counted with multiplicity. -/
theorem splits_of_local_roots (b c w : ℤ)
    (hits : ∀ T : ℕ, 0 < T → ∃ n : ℤ, n^2+b*n+c ≡ w [ZMOD T]) :
    ∃ u v : ℤ, u+v = -b ∧ u*v = c-w := by
  let D := b^2-4*(c-w)
  let T := 4*D.natAbs.factorial^2
  obtain ⟨n,cl⟩ := hits T (by dsimp [T]; positivity)
  have disc : (2*n+b)^2 ≡ D [ZMOD T] := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp cl
    apply Int.modEq_iff_dvd.mpr
    exact ⟨4*z,by dsimp [D]; linear_combination 4*hz⟩
  obtain ⟨s,hs⟩ := PowerIndex.bounded_power_test D.natAbs (by decide : 0<2) le_rfl disc
  have parity : s % 2 = b % 2 := by
    have square : s^2 % 2 = b^2 % 2 := by
      rw [←hs]
      dsimp [D]
      omega
    have red (z : ℤ) : z^2 % 2 = z % 2 := by
      rw [pow_two,Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one z with h|h <;> rw [h] <;> decide
    simpa only [red] using square
  let u := (s-b)/2
  have twice : 2*u = s-b := by dsimp [u]; omega
  refine ⟨u,-b-u,by ring,?_⟩
  dsimp [D] at hs
  rw [show s=2*u+b by omega] at hs
  nlinarith only [hs]

#print axioms common_dvd_of_product
#print axioms splits_of_local_roots
end Arxiv.«2211.10788».QuadraticIndex
