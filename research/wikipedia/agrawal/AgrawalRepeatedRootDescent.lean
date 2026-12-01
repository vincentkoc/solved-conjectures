import FormalConjectures.Wikipedia.Agrawal
import AgrawalSquareZeroTransfer

/-! Descent of the original cyclic polynomial identity at a repeated prime divisor. -/

open Polynomial
namespace AgrawalConjecture.HarmonicPeriods

/-- The polynomial quotient equality occurring in both pinned statements. -/
def Passes (n r : ℕ) : Prop :=
  let x := (X : (ZMod n)[X])
  let I := Ideal.span ({x^r-1} : Set (ZMod n)[X])
  Ideal.Quotient.mk I ((x-1)^n) = Ideal.Quotient.mk I (x^n-1)

private theorem evaluate {n r : ℕ} (h : Passes n r) {R : Type*} [CommRing R]
    (f : ZMod n →+* R) {x : R} (root : x^r=1) : (x-1)^n=x^n-1 := by
  let Xn := (X : (ZMod n)[X])
  have hd : Xn^r-1 ∣ (Xn-1)^n-(Xn^n-1) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have mapped := map_dvd (eval₂RingHom f x) hd
  simp [Xn,map_sub,map_pow,root] at mapped
  exact sub_eq_zero.mp mapped

/-- Descent at a repeated odd prime, evaluated at any root of unity in a square-zero lift. -/
theorem repeated_at_root {n r p : ℕ} [Fact p.Prime]
    (h : Passes n r) (hr : 0 < r) (cop : n.Coprime r) (hp : p ∣ n)
    {R : Type*} [CommRing R] (f : ZMod n →+* R) (sq : (p:R)^2=0)
    {x : R} (root : x^r=1) : (x-1)^p=x^p-1 := by
  let c := n^(r.totient-1)
  let y := x^c
  have yr : y^r=1 := by
    dsimp [y]; rw [←pow_mul,Nat.mul_comm,pow_mul,root,one_pow]
  have xy : y^n=x := by
    have pos := Nat.totient_pos.mpr hr
    have eq : c*n ≡ 1 [MOD r] := by
      dsimp [c]; rw [←pow_succ, show r.totient-1+1=r.totient by omega]
      exact Nat.ModEq.pow_totient cop
    simpa only [y,←pow_mul,pow_one] using pow_eq_pow_of_modEq eq root
  have pr : (y^p)^r=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,yr,one_pow]
  have ep := evaluate h f pr
  have en := evaluate h f yr
  have div : (p:R) ∣ (y-1)^p-(y^p-1) := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with two | odd
    · subst p
      exact ⟨1-y, by push_cast; ring⟩
    · rw [binomial_defect (Nat.odd_iff.mpr odd) y,add_sub_cancel_left]
      exact dvd_mul_right _ _
  have lift := lift_equal_powers (Fact.out : p.Prime).pos hp sq div
  calc
    (x-1)^p = ((y-1)^n)^p := by rw [en,xy]
    _ = ((y-1)^p)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n p]
    _ = (y^p-1)^n := lift
    _ = (y^p)^n-1 := ep
    _ = x^p-1 := by rw [←pow_mul,Nat.mul_comm p n,pow_mul,xy]

#print axioms AgrawalConjecture.HarmonicPeriods.repeated_at_root
end AgrawalConjecture.HarmonicPeriods
