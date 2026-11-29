import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! Every even ordinate has an odd abscissa on the Jones curve over the 2-adic integers. -/
namespace CunninghamChain.JonesCubicCurve
open Polynomial
noncomputable section

theorem local_even_ordinate (b : ℤ_[2]) :
    ∃! x : ℤ_[2], (2*b)^2=x^3+6*x-11 := by
  let f : (ℤ_[2])[X] := X^3+C 6*X-C (11+(2*b)^2)
  have ev (z : ℤ_[2]) : f.aeval z=z^3+6*z-(11+(2*b)^2) := by simp [f]
  have der : ‖f.derivative.aeval (1:ℤ_[2])‖=1 := by
    have d : f.derivative=C 3*X^2+C 6 := by
      unfold f
      rw [derivative_sub,derivative_add,derivative_C]
      norm_num
    have e : f.derivative.aeval (1:ℤ_[2])=(9:ℕ) := by rw [d]; norm_num
    rw [e]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have small : ‖f.aeval (1:ℤ_[2])‖<‖f.derivative.aeval (1:ℤ_[2])‖^2 := by
    rw [der,one_pow,PadicInt.norm_lt_one_iff_dvd,ev]
    exact ⟨-2*(1+b^2),by norm_num; ring⟩
  obtain ⟨x,hx,_,_,unique⟩ := hensels_lemma small
  rw [der] at unique
  refine ⟨x,by rw [ev] at hx; linear_combination -hx,?_⟩
  intro z hz
  apply unique z
  · rw [ev]
    linear_combination -hz
  · have red : (2*(PadicInt.toZMod b))^2=(PadicInt.toZMod z)^3+6*PadicInt.toZMod z-11 := by
      simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat] using congrArg PadicInt.toZMod hz
    have parity : ∀ a b : ZMod 2, (2*b)^2=a^3+6*a-11 → a=1 := by decide
    rw [PadicInt.norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_one,parity _ _ red,sub_self]

#print axioms local_even_ordinate
end
end CunninghamChain.JonesCubicCurve
