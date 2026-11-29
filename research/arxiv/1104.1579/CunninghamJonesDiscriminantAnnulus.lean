import CunninghamJonesMacroscopicFactor

/-! The powers of the root norms have a uniform bound independent of degree. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial JonesDyadic
open scoped Polynomial

theorem annulus {t j : ℕ} (ht : 3 ≤ t) (ho : Odd t)
    {z : ℂ} (hz : ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℂ)).IsRoot z) :
    1 < ‖z‖ ∧ ‖z‖^j ≤ (2 : ℝ)^(t+1) := by
  let m := jonesConstant t
  have rel := constant_relation ho
  have ht8 : 2^3≤2^t := Nat.pow_le_pow_right (by decide) ht
  have hm : 2≤ m := by dsimp [m]; omega
  have mlt : 2*m<2^(t+1) := by dsimp [m];rw [pow_succ];omega
  let f := Int.castRingHom ℂ
  have e := congrArg (fun p : ℂ[X] => p.eval z) (jones_geometric_map f m j)
  change ((jonesSumPolynomial m j).map f).eval z=0 at hz
  have eq : 0=z^(j+1)+((m:ℂ)-1)*z-m := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,hz,mul_zero,f,
      Int.coe_castRingHom,Int.cast_natCast] using e
  have he : z^(j+1)=(m:ℂ)-((m:ℂ)-1)*z := by linear_combination -eq
  have sep := (jones_root_distance hm hz).1
  have size : (2:ℝ)≤ m := by exact_mod_cast hm
  have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have up := norm_sub_le (m:ℂ) (((m:ℂ)-1)*z)
  rw [←he,norm_pow,norm_mul,nm,Complex.norm_natCast,pow_succ] at up
  have crude : ‖z‖^j≤2*(m:ℝ) := by
    apply le_of_mul_le_mul_right (a:=‖z‖) _ (by linarith)
    nlinarith [mul_nonneg (show (0:ℝ)≤ m by positivity) (sub_nonneg.mpr sep.le)]
  exact ⟨sep,crude.trans (by exact_mod_cast mlt.le)⟩

theorem evaluation_lower {t j : ℕ} (ht : 0 < t) (ho : Odd t) (hj : t < j)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) : 2^(t+1) ≤ (A.eval (-2)).natAbs := by
  obtain ⟨_,_,dv,he⟩ := hA
  have nz : A.eval (-2) ≠ 0 := by
    obtain ⟨B,hB⟩ := dv
    intro hz
    apply evaluation_ne_zero ho hj.ne'
    rw [hB,eval_mul,hz,zero_mul]
  have h := factor_evaluation_dvd ht ho dv he
  rw [min_eq_left hj.le] at h
  simpa only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl] using
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr h))

theorem simple_complex_factor {A : ℤ[X]} (ha : A.Monic) (ia : Irreducible A) :
    (A.map (Int.castRingHom ℂ)).Separable := by
  have ir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast ha.isPrimitive).mp ia
  have h := ir.separable.map (f:=algebraMap ℚ ℂ)
  rw [Polynomial.map_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from Subsingleton.elim ..] at h
  exact h

#print axioms annulus
#print axioms evaluation_lower
end CunninghamChain.JonesDiscriminant
