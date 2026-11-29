import Green33DefectOneFiberReduction
import Green33DefectOneIntegralFrobenius
import Green33DefectOneIntegralIdempotents

/-! Dilation by a prime coprime to the scalar fixes a scaled idempotent
whenever its dilate still satisfies the same quadratic in the fibre quotient. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

theorem scaled_power {R:Type*} [CommRing R] (C P:R) (hp:P^2=C*P) (n:ℕ):
    P^(n+1)=C^n*P:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    calc P^(n+1+1)=P^(n+1)*P:=pow_succ ..
         _=C^n*(P^2):=by rw [ih,pow_two,mul_assoc]
         _=C^(n+1)*P:=by rw [hp,pow_succ,mul_assoc]

theorem prime_descent (C p:ℕ) [Fact p.Prime] (cp:C.Coprime p) (A:Mask (E×F))
    (orig:(reduceRows E F A)^2=C*(reduceRows E F A))
    (dest:(reduceRows E F (push (scale p _) A))^2=C*(reduceRows E F (push (scale p _) A))):
    reduceRows E F A=reduceRows E F (push (scale p _) A):=by
  let R:=FiberRing E F
  let P:R:=reduceRows E F A
  let Q:R:=reduceRows E F (push (scale p _) A)
  have pp:p.Prime:=Fact.out
  have ne:(C:ZMod p)≠0:=by
    intro h; exact (pp.coprime_iff_not_dvd.mp cp.symm) ((ZMod.natCast_eq_zero_iff C p).mp h)
  have fm:(p:ℤ)∣(C:ℤ)^(p-1)-1:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one ne
  obtain ⟨v,hv⟩:=fm
  have fmR:(p:R)∣(C:R)^(p-1)-1:=by
    refine ⟨(v:R),?_⟩
    exact_mod_cast congrArg (fun a:ℤ=>(a:R)) hv
  have pow:P^p=(C:R)^(p-1)*P:=by
    have h:=scaled_power (C:R) P orig (p-1)
    rwa [Nat.sub_add_cancel pp.pos] at h
  have d1:(p:R)∣P^p-P:=by
    rw [pow,←sub_one_mul]
    exact fmR.trans (dvd_mul_right _ _)
  obtain ⟨V,hV⟩:=integral_frobenius A p
  have d2:(p:R)∣P^p-Q:=by
    refine ⟨reduceRows E F V,?_⟩
    simpa only [map_sub,map_pow,map_mul,map_natCast,P,Q] using congrArg (reduceRows E F) hV
  have seed:(p:R)∣P-Q:=by
    convert dvd_sub d2 d1 using 1 <;> ring
  apply sub_eq_zero.mp
  exact separated_rows p pp.two_le (P-Q) (idempotent_lifts (p:R) (C:R) P Q orig dest (IsCoprime.pow_left (m:=2) (cp.cast (R:=R))) seed)

#print axioms prime_descent
end
end Green33FiniteDefectOne
