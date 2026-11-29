import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! An integral Newton step lifts a root modulo the cube of a Bézout
constant to all powers of that constant, preserving its residue class. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial

def BezoutValue (f : ℤ[X]) (D : ℤ) : Prop :=
  ∃ A B : ℤ[X], f*A + f.derivative*B = C D

theorem resultant_bezout (f : ℤ[X]) (hd : 0 < f.natDegree) :
    BezoutValue f (f.resultant f.derivative f.natDegree f.derivative.natDegree) := by
  obtain ⟨a,b,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl
    (Or.inl hd.ne')
  exact ⟨a,b,eq⟩

theorem root_class_unit {x y D : ℤ} (eq : x ≡ y [ZMOD D]) (hu : IsCoprime y D) :
    IsCoprime x D := by
  obtain ⟨a,b,bez⟩ := hu
  obtain ⟨k,hk⟩ := eq.dvd
  refine ⟨a,b+a*k,?_⟩
  linear_combination bez - a*hk

private theorem newton_bezout_step {f : ℤ[X]} {D x h : ℤ} (hb : BezoutValue f D)
    (hr : D^3*h ∣ f.eval x) :
    ∃ y : ℤ, y ≡ x [ZMOD D] ∧ D^3*(D*h) ∣ f.eval y := by
  obtain ⟨A,B,ident⟩ := hb
  have bez := congrArg (Polynomial.eval x) ident
  simp only [eval_add,eval_mul,eval_C] at bez
  obtain ⟨c,hc⟩ := hr
  let step := -(D^2*h*c*B.eval x)
  obtain ⟨t,ht⟩ := exists_mul_sq_add_linear_part_eq_eval_add f x step
  refine ⟨x+step,Int.modEq_iff_dvd.mpr ⟨D*h*c*B.eval x,by dsimp [step];ring⟩,?_⟩
  refine ⟨t*h*c^2*(B.eval x)^2 + D*h*c^2*A.eval x,?_⟩
  rw [← ht]
  dsimp [step]
  linear_combination -(D^2*h*c)*bez + (1+D^2*h*c*A.eval x)*hc

theorem lift_bezout_cube {f : ℤ[X]} {D a : ℤ} (hb : BezoutValue f D)
    (ha : D^3 ∣ f.eval a) (e : ℕ) :
    ∃ x : ℤ, x ≡ a [ZMOD D] ∧ D^e ∣ f.eval x := by
  have all (k : ℕ) : ∃ x : ℤ, x ≡ a [ZMOD D] ∧ D^3*D^k ∣ f.eval x := by
    induction k with
    | zero => exact ⟨a,Int.ModEq.refl _,by simpa using ha⟩
    | succ k ih =>
      obtain ⟨x,hx,hr⟩ := ih
      obtain ⟨y,hy,hit⟩ := newton_bezout_step hb hr
      exact ⟨y,hy.trans hx,by simpa only [pow_succ',mul_assoc] using hit⟩
  obtain ⟨x,hx,hr⟩ := all e
  exact ⟨x,hx,(dvd_mul_left (D^e) (D^3)).trans hr⟩

#print axioms resultant_bezout
#print axioms root_class_unit
#print axioms lift_bezout_cube
end Arxiv.«2211.10788».PrimeFibre
