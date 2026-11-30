import Mathlib

/-! # Interpolation between the transverse and coincident graph overlaps -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real

theorem mixture_bound {a z t : ℝ} (ha : 0≤ a) (a1 : a≤1)
    (hz : 0≤ z) (t0 : 0≤ t) (t1 : t≤1) :
    1+a*(z^t-1)≤(1+a*(z-1))^t := by
  have h := (Real.concaveOn_rpow t0 t1).2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (show z∈Set.Ici 0 from hz) (sub_nonneg.mpr a1) ha (by ring : (1-a)+a=1)
  simp only [smul_eq_mul,one_rpow,mul_one] at h
  rw [show 1+a*(z^t-1)=1-a+a*z^t by ring,show 1+a*(z-1)=1-a+a*z by ring]
  exact h

theorem overlap_interpolates {r j : ℕ} (rpos : 0< r) (hj : j≤ r) :
    1+((2:ℝ)^j-1)/((2:ℝ)^r-1)^2 ≤ (((2:ℝ)^r)/((2:ℝ)^r-1))^((j:ℝ)/r) := by
  let m := (2:ℝ)^r
  have mr : 2≤ m := by
    calc (2:ℝ) = 2^(1:ℕ) := by ring
         _ ≤ m := pow_le_pow_right₀ (by norm_num) rpos
  have mp : 0< m := by linarith
  have pos : 0< m-1 := by linarith
  have rr : 0<(r:ℝ) := by exact_mod_cast rpos
  have power : m^((j:ℝ)/r)=(2:ℝ)^j := by
    dsimp [m]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    rw [show (r:ℝ)*((j:ℝ)/r)=j by field_simp,Real.rpow_natCast]
  have a1 : 1/(m-1)^2≤1 := by
    apply (div_le_one (sq_pos_of_pos pos)).mpr
    nlinarith [sq_nonneg (m-2)]
  have interp := mixture_bound (a:=1/(m-1)^2) (by positivity) a1 mp.le
    (div_nonneg (Nat.cast_nonneg j) rr.le) ((div_le_one rr).mpr (by exact_mod_cast hj))
  rw [power] at interp
  change 1+_/((m-1)^2)≤(m/(m-1))^_
  calc
    _ = 1+1/(m-1)^2*((2:ℝ)^j-1) := by ring
    _ ≤ _ := interp
    _ = _ := by congr 1;field_simp <;> ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.mixture_bound
#print axioms Green51FixedCodimensionFlats.overlap_interpolates
