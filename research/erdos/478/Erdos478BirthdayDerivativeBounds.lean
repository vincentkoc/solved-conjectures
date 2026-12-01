import Erdos478SharpBirthdayEnvelope
import Mathlib.Algebra.Polynomial.Derivative

/-! Removing two distinguished singleton labels can only increase the
conditional probability of avoiding every other collision. The first
two derivative identities give a coefficientwise proof. -/
namespace Erdos478.BirthdayBounds
open Polynomial
open scoped Polynomial

def derivativeBounds (N : ℕ) (P : ℕ[X]) : Prop :=
  ∃ U W : ℕ[X],(N : ℕ[X])*P=(1+X)*derivative P+U ∧
    (N : ℕ[X])^2*P=(1+X)^2*derivative (derivative P)+(N : ℕ[X])*P+W

theorem derivative_bounds_one : derivativeBounds 0 1 := by
  refine ⟨0,0,?_,?_⟩ <;> simp

theorem append_fiber {N : ℕ} {P : ℕ[X]} (bounds : derivativeBounds N P) (b : ℕ) :
    derivativeBounds (N+(b+1)) (P*factor (b+1)) := by
  obtain ⟨U,W,one,two⟩ := bounds
  let a : ℕ[X] := b+1
  let f := factor (b+1)
  have df : derivative f=a := by simp [f,factor,a,derivative_mul]
  have da : derivative a=0 := by simp [a]
  have first : derivative (P*f)=derivative P*f+P*a := by rw [derivative_mul,df]
  have second : derivative (derivative (P*f))=derivative (derivative P)*f+2*derivative P*a := by
    rw [first,derivative_add,derivative_mul,derivative_mul,df,da];ring
  have conv : ((N+(b+1) : ℕ) : ℕ[X])=(N : ℕ[X])+a := by simp [a]
  have form : f=(1+X)+(b : ℕ[X])*X := by simp [f,factor];ring
  refine ⟨U*f+P*a*(b : ℕ[X])*X,W*f+2*a*(U*f+(1+X)*derivative P*(b : ℕ[X])*X)+a*(b : ℕ[X])*P*f,?_,?_⟩
  · change _=(1+X)*derivative (P*f)+_
    change _*(P*f)=_
    rw [conv,first]
    calc
      _=((N : ℕ[X])*P)*f+a*P*f := by ring
      _=_ := by rw [one,form];ring
  · change _=(1+X)^2*derivative (derivative (P*f))+_+_
    change _*(P*f)=(1+X)^2*derivative (derivative (P*f))+_*(P*f)+_
    rw [conv,second]
    calc
      _=((N : ℕ[X])^2*P)*f+2*a*((N : ℕ[X])*P)*f+a^2*P*f := by ring
      _=_ := by
        rw [two,show ((N : ℕ[X])+a)*(P*f)=((N : ℕ[X])*P)*f+a*P*f by ring,one,form]
        dsimp [a];ring

#print axioms derivativeBounds
#print axioms derivative_bounds_one
#print axioms append_fiber
end Erdos478.BirthdayBounds
