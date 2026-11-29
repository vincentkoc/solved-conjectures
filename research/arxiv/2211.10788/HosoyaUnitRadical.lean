import HosoyaIntegralSquarefreeRadical
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! On units a factor of the parameter itself contributes no roots.
Every monic index polynomial has a monic separable representative with
nonzero constant term and two integral divisibilities certifying it. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial
noncomputable section

structure UnitReduction (f g : ℤ[X]) : Prop where
  monic : g.Monic
  separable : (g.map (Int.castRingHom ℚ)).Separable
  constant_ne : g.eval 0 ≠ 0
  divides : g ∣ f
  clears : ∃ j e : ℕ, 0 < e ∧ f ∣ X^j*g^e

theorem exists_unit_reduction {f : ℤ[X]} (hm : f.Monic) : ∃ g : ℤ[X], UnitReduction f g := by
  obtain ⟨r,mon,sep,dv,e,pos,bound⟩ := integral_separable_radical hm
  by_cases hz : r.eval 0=0
  · obtain ⟨g,fac⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using hz : r.coeff 0=0)
    have gm : g.Monic := monic_X.of_mul_monic_left (fac ▸ mon)
    have sf : ((X:ℚ[X])*g.map (Int.castRingHom ℚ)).Separable := by simpa [fac] using sep
    have nz : g.eval 0 ≠ 0 := by
      intro h
      obtain ⟨k,eq⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using h : g.coeff 0=0)
      apply not_isUnit_X (R:=ℚ)
      apply sf.squarefree (X:ℚ[X])
      exact ⟨k.map (Int.castRingHom ℚ),by simp [eq,mul_assoc]⟩
    refine ⟨g,gm,sf.of_mul_right,nz,((dvd_mul_left g X).trans (fac ▸ dv)),e,e,pos,?_⟩
    simpa only [fac,mul_pow] using bound
  · exact ⟨r,mon,sep,hz,dv,0,e,pos,by simpa using bound⟩

theorem UnitReduction.iff_intersective {f g : ℤ[X]} (h : UnitReduction f g) :
    PrimeIntersective f ↔ PrimeIntersective g := by
  obtain ⟨j,e,pos,fg⟩ := h.clears
  have at_x {u v : ℤ[X]} (dv : u ∣ v) (x : ℤ) : u.eval x ∣ v.eval x := by
    obtain ⟨t,rfl⟩ := dv
    exact ⟨t.eval x,eval_mul⟩
  constructor
  · intro all m mp
    obtain ⟨x,unit,hit⟩ := all (m^e) (pow_pos mp _)
    have raw := hit.trans (at_x fg x)
    simp only [eval_mul,eval_pow,eval_X] at raw
    have residual := (unit.symm.pow_right (n:=j)).dvd_of_dvd_mul_left raw
    rw [Nat.cast_pow] at residual
    refine ⟨x,unit.of_isCoprime_of_dvd_right ?_,(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd pos.ne').mp residual⟩
    rw [Nat.cast_pow]
    exact dvd_pow_self _ pos.ne'
  · intro all m mp
    obtain ⟨x,unit,hit⟩ := all m mp
    exact ⟨x,unit,hit.trans (at_x h.divides x)⟩

#print axioms exists_unit_reduction
#print axioms UnitReduction.iff_intersective
end
end Arxiv.«2211.10788».PrimeFibre
