import CunninghamJonesQuadraticRootTrace
import CunninghamJonesTraceBezoutTwentysix

/-! The two integer coefficients of a quadratic divisor give an absolute height bound. -/
namespace CunninghamChain.JonesQuadraticTrace

theorem norm_bounds {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (radius : 1 ≤ ‖z‖)
    (root : (m:ℂ)+z*value z (List.replicate 26 1)=0)
    (aff : z^27=(m:ℂ)-((m:ℂ)-1)*z) :
    ‖z‖^26 ≤ 2*m ∧ (m:ℝ) ≤ 26*‖z‖^26 := by
  constructor
  · have h := norm_sub_le (m:ℂ) (((m:ℂ)-1)*z)
    rw [←aff,norm_pow,norm_mul,Complex.norm_natCast] at h
    have mm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have nn := sub_nonneg.mpr mm
    have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg nn]
    rw [nm,pow_succ] at h
    have non : 0 ≤ (m:ℝ) := by positivity
    have hr := mul_le_mul_of_nonneg_left radius non
    have prod : ‖z‖^26*‖z‖ ≤ (2*m)*‖z‖ := by nlinarith only [h,hr,radius]
    exact le_of_mul_le_mul_right prod (by linarith)
  · have e : (m:ℂ)=-(z*value z (List.replicate 26 1)) := eq_neg_of_add_eq_zero_left root
    have ne:=congrArg norm e
    rw [Complex.norm_natCast,norm_neg,norm_mul] at ne
    have le:=norm_value z radius (List.replicate 26 1) 25 (by decide)
    have c : lengthBound (List.replicate 26 1)=26 := by decide
    rw [c,Nat.cast_ofNat] at le
    rw [ne,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left le (norm_nonneg z)]

theorem linear_zero {m : ℕ} {s b : ℤ} {z : ℂ} (zz : z^2=(s:ℂ)*z-b) (nz : z.im≠0)
    (root : (m:ℂ)+z*value z (List.replicate 26 1)=0) :
    (pair s b (0::List.replicate 26 1)).2=0 := by
  let h:=value_pair s b z zz (0::List.replicate 26 1)
  rw [show value z (0::List.replicate 26 1)=z*value z (List.replicate 26 1) by simp only [value,Int.cast_zero,zero_add]] at h
  rw [h] at root
  have hi:=congrArg Complex.im root
  simp [Complex.add_im,Complex.mul_im] at hi
  rcases hi with h|h
  · exact_mod_cast h
  · exact (nz h).elim

theorem bounded_from_trace {s : ℤ} {b : ℕ} (T : trace s b squarePart=0)
    (lin : (pair s (b:ℤ) (0::List.replicate 26 1)).2=0) : b ≤ bezoutConstant := by
  have zero : ((b:ℤ):ZMod b)=0 := by simp
  have tr:=trace_mod s b zero squarePart
  have one:=zero_linear s b zero (List.replicate 26 1)
  rw [T,Int.cast_zero] at tr
  rw [lin,Int.cast_zero] at one
  have bz:=bezout_certificate (s:ZMod b)
  rw [←tr,←one,mul_zero,mul_zero,add_zero] at bz
  exact Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp bz.symm)

theorem quadratic_height {m : ℕ} (hm : 2 ≤ m) {s : ℤ} {b : ℕ} {z : ℂ}
    (zz : z^2=(s:ℂ)*z-b) (nz : z.im≠0) (tr : (s:ℝ)=2*z.re)
    (norm : (b:ℝ)=‖z‖^2) (rad : 1 ≤ ‖z‖) (root : (m:ℂ)+z*value z (List.replicate 26 1)=0)
    (aff : z^27=(m:ℂ)-((m:ℂ)-1)*z) : m ≤ 26*bezoutConstant^13 := by
  have zzi : z^2=(s:ℂ)*z-((b:ℤ):ℂ) := by simpa using zz
  obtain ⟨height,upper⟩:=norm_bounds hm rad root aff
  have bound : b ≤ bezoutConstant := by
    by_cases small : b ≤ 656617631840774946
    · exact small.trans (by decide)
    apply bounded_from_trace (s:=s) _ (linear_zero zzi nz root)
    refine force_trace (w:=value z squarePart) (E:=value z squareError)
      (m:=(m:ℝ)) (D:=67108864) (L:=38452197089912896) (by positivity)
      (by norm_num) rad height (error_bound z rad) ?_ (trace_re zzi tr squarePart) ?_
    · have h:=square_certificate z
      have e : z*value z (List.replicate 26 1)=-(m:ℂ) := by linear_combination root
      rw [e] at h
      push_cast
      linear_combination -h
    · rw [←norm]
      have big : (656617631840774946:ℝ) < b := by exact_mod_cast (lt_of_not_ge small)
      linarith
  have le : (m:ℝ) ≤ 26*(b:ℝ)^13 := by rw [norm,←pow_mul];exact upper
  exact (show m ≤ 26*b^13 by exact_mod_cast le).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 13))

#print axioms quadratic_height
end CunninghamChain.JonesQuadraticTrace
