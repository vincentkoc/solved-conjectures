import HosoyaPrimePolynomialRoots

/-! A single unit root modulo the cube of a positive Bézout constant
settles every prime power supported on it. Outside it only roots modulo
primes are needed. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial

private theorem regular_step {f : ℤ[X]} {D p x h : ℤ} (hb : BezoutValue f D)
    (cp : IsCoprime D p) (hr : p*h ∣ f.eval x) :
    ∃ y : ℤ, y ≡ x [ZMOD p] ∧ p*(p*h) ∣ f.eval y := by
  obtain ⟨A,B,ident⟩ := hb
  have bez := congrArg (Polynomial.eval x) ident
  simp only [eval_add,eval_mul,eval_C] at bez
  obtain ⟨u,v,one⟩ := cp
  obtain ⟨c,hc⟩ := hr
  let step := -(p*h*c*B.eval x*u)
  obtain ⟨t,ht⟩ := exists_mul_sq_add_linear_part_eq_eval_add f x step
  refine ⟨x+step,Int.modEq_iff_dvd.mpr ⟨h*c*B.eval x*u,by dsimp [step];ring⟩,?_⟩
  refine ⟨c*(v+h*c*A.eval x*u) + t*h*c^2*(B.eval x)^2*u^2,?_⟩
  rw [← ht]
  dsimp [step]
  linear_combination -(p*h*c*u)*bez - (p*h*c)*one + (1+p*h*c*u*A.eval x)*hc

private theorem unit_lift_regular {f : ℤ[X]} {D : ℤ} {p : ℕ} (hb : BezoutValue f D)
    (cp : IsCoprime D (p:ℤ)) (root : UnitRoot f p) (e : ℕ) : UnitRoot f (p^(e+1)) := by
  obtain ⟨a,au,fa⟩ := root
  have lifts (k : ℕ) : ∃ x : ℤ, x ≡ a [ZMOD p] ∧ (p:ℤ)*(p:ℤ)^k ∣ f.eval x := by
    induction k with
    | zero => exact ⟨a,Int.ModEq.refl _,by simpa using fa⟩
    | succ k ih =>
      obtain ⟨x,cl,hr⟩ := ih
      obtain ⟨y,eq,z⟩ := regular_step hb cp hr
      exact ⟨y,eq.trans cl,by simpa only [pow_succ',mul_assoc] using z⟩
  obtain ⟨x,eq,z⟩ := lifts e
  refine ⟨x,by simpa only [Nat.cast_pow] using (root_class_unit eq au).pow_right (n:=e+1),?_⟩
  simpa only [Nat.cast_pow,pow_succ',Nat.cast_mul] using z

theorem bezout_local_test {f : ℤ[X]} {D : ℕ} (pos : 0 < D) (hb : BezoutValue f (D:ℤ)) :
    PrimeIntersective f ↔ UnitRoot f (D^3) ∧ ∀ p : ℕ, p.Prime → ¬p ∣ D → UnitRoot f p := by
  refine ⟨fun all => ⟨all _ (pow_pos pos _),fun p pp _ => all _ pp.pos⟩,?_⟩
  rintro ⟨⟨a,unit,hit⟩,regular⟩
  apply (prime_power_test f).mpr
  intro p pp e
  by_cases bad : p ∣ D
  · have dv : (p:ℤ) ∣ D := by exact_mod_cast bad
    have u : IsCoprime a (D:ℤ) := unit.of_isCoprime_of_dvd_right (by
      push_cast
      exact dvd_pow_self _ (by decide : 3≠0))
    obtain ⟨x,cl,z⟩ := lift_bezout_cube hb (by simpa only [Nat.cast_pow] using hit) (e+1)
    have ux := (root_class_unit cl u).of_isCoprime_of_dvd_right dv
    refine ⟨x,by simpa only [Nat.cast_pow] using ux.pow_right (n:=e+1),?_⟩
    simpa only [Nat.cast_pow] using (pow_dvd_pow_of_dvd dv (e+1)).trans z
  · exact unit_lift_regular hb (pp.coprime_iff_not_dvd.mpr bad).symm.isCoprime (regular p pp bad) e

#print axioms bezout_local_test
end Arxiv.«2211.10788».PrimeFibre
