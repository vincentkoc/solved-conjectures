import CunninghamJonesRungeTraceSize
import CunninghamJonesRungeConjugate
import CunninghamJonesRungeDivisibility

/-! An unconditional, degree-dependent bound for monic quadratic divisors in every even degree at least four. -/
open Polynomial Finset
open CunninghamChain.JonesQuadraticTrace
namespace CunninghamChain.JonesRunge

noncomputable def normBound (k : ℕ) : ℕ :=
  max (2*lengthBound (coefficients (residual (k+1)))^2) (2*obstruction k).natAbs

noncomputable def constantBound (q : ℕ) : ℕ := 2*q*normBound (q-1)^q

theorem height_at_root {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m) {s : ℤ} {b : ℕ} {z : ℂ}
    (zz : z^2=(s:ℂ)*z-((b:ℤ):ℂ)) (nz : z.im≠0) (tr : (s:ℝ)=2*z.re)
    (norm : (b:ℝ)=‖z‖^2) (rad : 1 ≤ ‖z‖)
    (root : (m:ℂ)+z*value z (List.replicate (2*(k+1)) 1)=0)
    (aff : z^(2*(k+1)+1)=(m:ℂ)-((m:ℂ)-1)*z) : m ≤ constantBound (k+1) := by
  let l:=coefficients (truncation (k+1))
  let L:=lengthBound (coefficients (residual (k+1)))
  let D:=scale (k+1)
  have hsize:=size_bounds (2*k+1) hm rad
  rw [show 2*k+1+1=2*(k+1) by omega] at hsize
  obtain ⟨lo,up⟩:=hsize root aff
  have bound : b ≤ normBound k := by
    by_cases small : b ≤ 2*L^2
    · exact small.trans (le_max_left ..)
    apply le_trans (congruence_bound hk s b _ (geometric_linear_zero zz nz _ _ root)) (le_max_right ..)
    have Cpos : (1:ℝ) ≤ (D:ℝ) := by
      exact_mod_cast (show (1:ℤ) ≤ D from scale_pos (k+1))
    have big : (2:ℝ)*(L:ℝ)^2 < (b:ℝ) := by exact_mod_cast (lt_of_not_ge small)
    have large : 2*(L:ℝ)^2<(D:ℝ)^2*‖z‖^2 := by
      rw [norm] at big
      exact big.trans_le (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ Cpos))
    let f:=Int.castRingHom ℂ
    have rv := root
    rw [ones_value] at rv
    have residual_eq : (residual (k+1)).eval₂ f z =
        (value z l)^2+(((D:ℝ)^2*(m:ℝ):ℝ):ℂ) := by
      rw [value_coefficients,residual]
      simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,eval₂_finsetSum,f,
        Int.coe_castRingHom,Int.cast_pow,D,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_intCast,Complex.ofReal_natCast]
      linear_combination -((scale (k+1):ℂ)^2)*rv
    exact force_vanishing k (w:=value z l) (D:=(D:ℝ)) (by positivity) (by linarith) rad lo
      (residual_bound k rad) residual_eq (trace_re zz tr l) large
  have hpow : ‖z‖^(2*(k+1))=(b:ℝ)^(k+1) := by rw [norm,pow_mul]
  rw [hpow] at up
  have u : m ≤ (2*(k+1))*b^(k+1) := by exact_mod_cast up
  exact u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

theorem quadratic_constant_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {A : ℤ[X]}
    (mon : A.Monic) (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m (2*q)) :
    m ≤ constantBound q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  obtain ⟨s,b,z,zz,nz,tr,norm,rad,root,aff⟩ := even_root_data (k+1) hm mon deg dv
  have bp : 0 ≤ b := by exact_mod_cast ((sq_nonneg ‖z‖).trans_eq norm.symm : (0:ℝ) ≤ b)
  lift b to ℕ using bp
  exact height_at_root (by omega) hm (by simpa using zz) nz tr (by simpa using norm) rad root aff

#print axioms quadratic_constant_bound
end CunninghamChain.JonesRunge
