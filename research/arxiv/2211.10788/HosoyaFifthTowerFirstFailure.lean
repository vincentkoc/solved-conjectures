import HosoyaQuinticRadicals
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A first failure of a fifth-power Dickson test requires complete splitting
in the cyclotomic field of exactly that level. -/
namespace Arxiv.«2211.10788».FifthTower
open PrimaryObstructions DicksonDivisors

/-- First loss of a target preimage, while a source preimage still exists.
At exponent zero the preceding target equation has degree one. -/
def firstFailure (e p : ℕ) : Prop :=
  fails (5^(e+1)) p ∧ ∃ y : ZMod p, 11*D (5^e) y=27

private theorem negative_class_target {p : ℕ} [pr : Fact p.Prime] (hp : 11<p)
    (hm : 5∣p+1) (e : ℕ) : ∃ y : ZMod p, 11*D (5^e) y=27 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have r : p%5=4 := by omega
  have cast : (p:ZMod 5)=4 := by
    apply ZMod.val_injective 5
    rw [ZMod.val_natCast,r]; decide
  have sq : IsSquare (5:ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) (by omega)).mp
    rw [cast]; decide
  obtain ⟨s,hs⟩ := sq
  have s2 : s^2=5 := by simpa only [sq] using hs.symm
  have small {n : ℕ} (hn : 0<n) (lt : n<p) : (n:ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (fun h => (Nat.le_of_dvd hn h).not_gt lt)
  have two : (2:ZMod p)≠0 := by exact_mod_cast small (n:=2) (by decide) (by omega)
  have ell : (11:ZMod p)≠0 := by exact_mod_cast small (n:=11) (by decide) hp
  have den : (22:ZMod p)≠0 := by
    rw [show (22:ZMod p)=2*11 by norm_num]; exact mul_ne_zero two ell
  let u : ZMod p := (27+7*s)/22
  let v : ZMod p := (27-7*s)/22
  have pair : u*v=1 := by dsimp only [u,v]; field_simp; linear_combination -49*s2
  have nz : u≠0 := by intro eq; simp [eq] at pair
  have tr : 11*traceValue u=27 := by
    rw [traceValue,inv_eq_of_mul_eq_one_right pair]
    dsimp only [u,v]
    field_simp
    ring
  have cop : (5^e).Coprime (p-1) := Nat.Coprime.pow_left _ ((Nat.prime_five.coprime_iff_not_dvd).mpr (by omega))
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (x:=u)
    (cop.of_dvd_right (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)))
  refine ⟨traceValue (u^m),?_⟩
  rwa [eval_trace (pow_ne_zero _ nz),←pow_mul,Nat.mul_comm,pow_mul,hm]

theorem first_failure_splits {p e : ℕ} [pr : Fact p.Prime] (hp : 11<p)
    (h : firstFailure e p) : 5^(e+1)∣p-1 := by
  obtain ⟨⟨_,missing⟩,y,hy⟩ := h
  have dv : 5^(e+1)∣period p := by
    by_contra stop
    obtain ⟨z,hz⟩ := image_stabilizes (e:=e+1) (by decide : Nat.Prime 5) stop y
    exact missing ⟨z,hz ▸ hy⟩
  have left : p-1≠0 := by omega
  have right : p+1≠0 := by omega
  have p5 := Nat.prime_five
  rw [p5.pow_dvd_iff_le_factorization (period_pos pr.out).ne',period,
    Nat.factorization_lcm left right,Finsupp.sup_apply,le_max_iff,
    ←p5.pow_dvd_iff_le_factorization left,←p5.pow_dvd_iff_le_factorization right] at dv
  refine dv.resolve_right (fun d => missing (negative_class_target hp ?_ (e+1)))
  exact (dvd_pow_self 5 (Nat.succ_ne_zero e)).trans d

#print axioms first_failure_splits
end Arxiv.«2211.10788».FifthTower
