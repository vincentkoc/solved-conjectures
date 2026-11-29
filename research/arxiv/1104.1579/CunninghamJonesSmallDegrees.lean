import CunninghamJonesLucasFiniteSieve
import CunninghamJonesFirstParameter

/-! Reducible Jones coefficients in degrees below 35, under the totient condition. -/
namespace CunninghamChain.JonesLucasCoefficients
open Polynomial

private theorem two_irreducible (j : ℕ) (hj : 0 < j) :
    Irreducible ((jonesSumPolynomial 2 j).map (Int.castRingHom ℚ)) := by
  obtain ⟨deg,monic⟩ := jonesSumPolynomial_shape 2 j
  have mon := monic hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at deg; omega,?_⟩
  intro A B ha hb hab
  by_contra! degrees
  have la := jones_factor_constant_gt_one (by decide : 2 ≤ 2) ha (hab ▸ dvd_mul_right ..)
    (Nat.pos_of_ne_zero degrees.1)
  have lb := jones_factor_constant_gt_one (by decide : 2 ≤ 2) hb (hab ▸ dvd_mul_left ..)
    (Nat.pos_of_ne_zero degrees.2)
  have prod : A.coeff 0 * B.coeff 0 = 2 := by
    simpa [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow] using
      congrArg (fun P : ℤ[X] => P.coeff 0) hab
  have eq := congrArg Int.natAbs prod
  rw [Int.natAbs_mul] at eq
  change _ * _ = 2 at eq
  have := Nat.mul_le_mul la lb
  omega

/-- For every coefficient at least two and positive degree below 35 coprime to
its totient, the only reducible polynomial is Jones's exceptional cubic at six. -/
theorem small_degree_reducible_iff {m j : ℕ} (hm : 2 ≤ m) (hj : 0 < j) (bound : j < 35)
    (cop : j.Coprime m.totient) :
    ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) ↔ m = 6 ∧ j = 3 := by
  constructor
  · intro red
    have hm₃ : 3 ≤ m := by
      by_contra! h
      obtain rfl : m = 2 := by omega
      exact red (two_irreducible j hj)
    obtain rfl := six_of_small_reducible hm₃ hj bound cop red
    refine ⟨rfl,?_⟩
    have hj₂ : 2 ≤ j := by
      by_contra! h
      obtain rfl : j = 1 := by omega
      exact red (irreducible_above_lucas (by decide) (by decide) cop (by decide))
    by_contra ne
    exact red ((jones_first_parameter_irreducible_iff j hj₂).mpr ne)
  · rintro ⟨rfl,rfl⟩ hi
    exact (jones_first_parameter_irreducible_iff 3 (by decide)).mp hi rfl

/-- Without the totient hypothesis, reducible cubics have unbounded constant term.
The root at the displayed coefficient is −(k+1). -/
theorem arbitrarily_large_reducible_cubic (B : ℕ) :
    ∃ m > B, ¬Irreducible ((jonesSumPolynomial m 3).map (Int.castRingHom ℚ)) := by
  let k := B+1
  let m := (k+1)*(k^2+k+1)
  refine ⟨m,?_,?_⟩
  · have le : k+1 ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · intro hi
    have root : IsRoot ((jonesSumPolynomial m 3).map (Int.castRingHom ℚ)) (-(k+1:ℚ)) := by
      simp [IsRoot,jonesSumPolynomial,m,Finset.sum_range_succ,Polynomial.map_add,eval_add]
      ring
    have hd := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi root)
    rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape ..).1] at hd
    exact (by decide : (3 : ℕ) ≠ 1) hd

#print axioms small_degree_reducible_iff
#print axioms arbitrarily_large_reducible_cubic
end CunninghamChain.JonesLucasCoefficients
