import Green93PeriodRemainderTable
import Green93PeriodRootEnumeration

/-! The integer remainder Gram determinant of an arbitrary monic periodic divisor. -/

open Polynomial Matrix
open scoped Matrix
open Green93PeriodRootEnumeration Green93RootDifferenceDiscriminant Green93PeriodRemainderTable

namespace Green93RemainderDiscriminant

theorem discr_cast {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ‖(f.map (Int.castRingHom ℂ)).discr‖ = ‖(f.discr : ℂ)‖ := by
  let φ := Int.castRingHom ℂ
  have hF := hf.map φ
  have he := hf.natDegree_map φ
  have hc := resultant_deriv (natDegree_pos_iff_degree_pos.mp (he ▸ hd))
  have hz := congrArg φ (resultant_deriv (natDegree_pos_iff_degree_pos.mp hd))
  rw [derivative_map, he, resultant_map_map, hF.leadingCoeff] at hc
  rw [hf.leadingCoeff] at hz
  have eqn := hc.symm.trans hz
  have h := congrArg norm eqn
  simpa [φ, norm_mul, norm_pow] using h

theorem gram_nonneg {d m : ℕ} (R : Matrix (Fin d) (Fin m) ℤ) : 0 ≤ (R*Rᵀ).det := by
  let φ := Int.castRingHom ℝ
  let T := R.map φ
  have h := (posSemidef_self_mul_conjTranspose T).det_nonneg
  have hh : T.conjTranspose = (Rᵀ).map φ := by ext i j; simp [T]
  rw [hh] at h
  change 0 ≤ (R.map φ * Rᵀ.map φ).det at h
  rw [← Matrix.map_mul] at h
  have he : ((R*Rᵀ).map φ).det = φ (R*Rᵀ).det := (φ.map_det _).symm
  rw [he] at h
  change 0 ≤ ((R*Rᵀ).det : ℝ) at h
  exact_mod_cast h

theorem determinant {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {m : ℕ} (hm : 0 < m) (hp : f ∣ X^m-1) :
    |f.discr| * ((table f m)*(table f m)ᵀ).det = (m : ℤ)^f.natDegree := by
  obtain ⟨z, hi, hzm, hz, hpoly⟩ := enumerate hf hm hp
  have hn : f ≠ 1 := fun h => by simp [h] at hd
  have h := norm_determinant f hf hn hm z hi hzm hz
  rw [← absolute_discriminant hd z, ← hpoly, discr_cast hf hd] at h
  have hZ : |(f.discr : ℝ)| * |(((table f m)*(table f m)ᵀ).det : ℝ)| = (m:ℝ)^f.natDegree := by
    simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using h
  have hg : 0 ≤ (((table f m)*(table f m)ᵀ).det : ℝ) := by exact_mod_cast gram_nonneg (table f m)
  rw [abs_of_nonneg hg] at hZ
  exact_mod_cast hZ

end Green93RemainderDiscriminant
