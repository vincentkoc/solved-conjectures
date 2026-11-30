import Green41PyjamaPhaseRows
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import FormalConjectures.GreensOpenProblems.«41»

/-! # Projecting onto the normal of a rotated pyjama stripe -/

namespace Green41RotatedStripeProjection

open Complex Green41 Green41PyjamaPhaseRows
open scoped ComplexConjugate Pointwise

def proj (u x : ℂ) : ℝ := (conj u*x).re

theorem add (u v x : ℂ) : proj (u+v) x=proj u x+proj v x := by simp [proj,add_mul]

theorem scale (c : ℝ) (u x : ℂ) : proj ((c:ℂ)*u) x=c * proj u x := by
  simp [proj,mul_assoc]

theorem zero (x : ℂ) : proj 0 x=0 := by simp [proj]

theorem real_axis (u : ℂ) (x : ℝ) : proj u x=u.re*x := by simp [proj]

theorem rotated {u : ℂ} (hu : normSq u=1) (x : ℂ) (ε : ℝ) :
    x ∈ exp ((arg u:ℂ)*I) • pyjamaSet ε ↔ Near ε (proj u x) := by
  have norm : ‖u‖=1 := by
    rw [normSq_eq_norm_sq] at hu
    nlinarith [norm_nonneg u]
  have e : exp ((arg u:ℂ)*I)=u := by simpa only [norm,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I u
  have unit : u * conj u=1 := by rw [mul_conj,hu,ofReal_one]
  rw [e]
  constructor
  · rintro ⟨v,hv,rfl⟩
    change Near ε (conj u*(u*v)).re
    rw [←mul_assoc,mul_comm (conj u) u,unit,one_mul]
    exact hv
  · intro h
    exact ⟨conj u*x,h,by change u*(conj u*x)=x; rw [←mul_assoc,unit,one_mul]⟩

end Green41RotatedStripeProjection

#print axioms Green41RotatedStripeProjection.rotated
