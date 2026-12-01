import RudinQuadraticVandermonde

/-! Local square counts after fixing the residues of the roots modulo a unitary divisor. -/

set_option pp.fullNames true

open Finset Polynomial

namespace RudinsConjecture.Agreement

private theorem width_power (h m d N W : ℕ) (hh : 0<h) (hm : 0<m)
    (hv : m^(h^2) ≤ W^(h*(2*h+1))) (hw : d*W^2 ≤ m*N) :
    d^(2*h+1) ≤ m*N^(2*h+1) := by
  have h₁ : m^h ≤ W^(2*h+1) := by
    apply (Nat.pow_le_pow_iff_left hh.ne').mp
    simpa only [← pow_mul, sq, Nat.mul_comm (2*h+1) h] using hv
  have h₂ : m^(2*h) ≤ (W^2)^(2*h+1) := by
    convert Nat.pow_le_pow_left h₁ 2 using 1 <;> simp only [←pow_mul] <;> ring_nf
  have upper := Nat.pow_le_pow_left hw (2*h+1)
  rw [mul_pow, mul_pow] at upper
  have lo := (Nat.mul_le_mul_left (d^(2*h+1)) h₂).trans upper
  rw [pow_succ m] at lo
  apply Nat.le_of_mul_le_mul_left _ (show 0<m^(2*h) from pow_pos hm _)
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lo

private theorem square_width (q a N u v x y : ℕ) (hu : u<N) (hv : v<N)
    (hx : x^2=q*u+a) (hy : y^2=q*v+a) :
    (((x:ℤ)-y).natAbs)^2 ≤ q*N := by
  have big {i j z w : ℕ} (hj : j<N) (he : w≤z) (hi : z^2=q*j+a) (hk : w^2=q*i+a) :
      (z-w)^2 ≤ q*N := by
    have hz := Nat.sub_add_cancel he
    have ub := Nat.mul_le_mul_left q hj.le
    nlinarith only [hi,hk,ub,show z^2=(z-w+w)^2 by rw [hz],
      Nat.zero_le (q*i),Nat.zero_le ((z-w)*w)]
  rcases le_total y x with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    exact big hu h hx hy
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    exact big hv h hy hx

/-- If an odd number of distinct square roots belong to one residue class modulo d,
then the complementary factor m bounds the gain (d/N) to that odd power. -/
theorem unitary_fiber_power (h m d N a : ℕ) (hh : 0<h) (hm : 0<m) (hd : 0<d)
    (cop : d.Coprime m) (x : Fin (2*h+1) → ℕ) (inj : Function.Injective x)
    (members : ∀ i, ∃ j<N, x i ^ 2 = d*m*j+a)
    (same : ∀ i, x i ≡ x 0 [MOD d]) :
    d^(2*h+1) ≤ m*N^(2*h+1) := by
  choose j hj hx using members
  have delta (i) : (d:ℤ) ∣ (x i:ℤ)-x 0 := by
    exact Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr (same i)).symm)
  choose y hy using delta
  have repr (i) : (x i:ℤ) = (x 0:ℤ)+d*y i := by linarith only [hy i]
  have yi : Function.Injective y := by
    intro i k eq
    apply inj
    exact_mod_cast (show (x i:ℤ)=x k by rw [repr i,repr k,eq])
  obtain ⟨u,hu⟩ := normalized_congruence (m:ℤ) d (x 0) (by exact_mod_cast cop.isCoprime)
  let P : ℤ[X] := X*(X+C u)
  have ph : P.Monic := monic_X.mul (monic_X_add_C _)
  have pd : P.natDegree=2 := by
    change (X * (X + C u)).natDegree = 2
    rw [natDegree_mul X_ne_zero (monic_X_add_C u).ne_zero,natDegree_X,natDegree_X_add_C]
  have roots (i) : (m:ℤ) ∣ P.eval (y i) := by
    simp only [P, eval_mul, eval_X, eval_add, eval_C]
    apply hu
    rw [←repr i]
    have H (k) : (x k:ℤ)^2=(d:ℤ)*m*j k+a := by exact_mod_cast hx k
    use (d:ℤ)*(j i-j 0)
    rw [H i,H 0]
    ring
  let W := (m*N/d).sqrt
  have wh : d*W^2 ≤ m*N := by
    have := (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' (m*N/d))
    simpa [W, Nat.mul_comm] using this
  apply width_power h m d N W hh hm _ wh
  apply odd_spacing h m W y yi P ph pd roots
  intro i k
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le hd).mpr
  have he : (x k:ℤ)-x i = (d:ℤ)*(y k-y i) := by linear_combination repr k-repr i
  have hl := square_width (d*m) a N (j k) (j i) (x k) (x i) (hj k) (hj i) (hx k) (hx i)
  rw [he,Int.natAbs_mul,Int.natAbs_natCast,mul_pow] at hl
  apply Nat.le_of_mul_le_mul_left _ hd
  convert hl using 1 <;> ring

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.unitary_fiber_power
