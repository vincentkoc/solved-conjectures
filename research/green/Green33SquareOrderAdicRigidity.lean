import Mathlib

/-! An automorphism carrying an element to a scalar minus its square
locks all its residues to scalars once reduction at a prime is nilpotent. -/
namespace Green33SquareOrder
variable {R:Type*} [CommRing R]

theorem nilpotent_doubling (β:R≃+*R) (x:R) (eq:x^2+β x=0) (nil:IsNilpotent x):x=0:=by
  have stepEq : β x = -(x^2) := eq_neg_of_add_eq_zero_right eq
  have down (n:ℕ) (van:x^(2^n)=0):x=0:=by
    induction n with
    | zero=>simpa using van
    | succ n ih=>
      apply ih
      apply β.injective
      rw [map_zero,map_pow,stepEq,neg_pow,←pow_mul]
      have pw:(2:ℕ)*2^n=2^(n+1):=by rw [pow_succ,Nat.mul_comm]
      rw [pw,van,mul_zero]
  obtain ⟨m,hm⟩:=nil
  exact down m (pow_eq_zero_of_le (Nat.le_of_lt (show m<2^m from Nat.lt_two_pow_self)) hm)

theorem scalar_lifts (β:R≃+*R) (p:ℕ) (k:ℤ) (x:R) (eq:x^2+β x=k)
    (pk:(p:ℤ)∣k) (px:(p:R)∣x) (n:ℕ):
    ∃ a:ℤ,(p:ℤ)∣a ∧ (p:R)^(n+1)∣x-(a:R):=by
  induction n with
  | zero=>exact ⟨0,dvd_zero _,by simpa using px⟩
  | succ n ih=>
    obtain ⟨a,pa,lo⟩:=ih
    have ar:(p:R)∣(a:R):=by
      obtain ⟨z,hz⟩:=pa
      exact ⟨(z:R),by rw [hz,Int.cast_mul,Int.cast_natCast]⟩
    have hi:(p:R)∣x+a:=dvd_add px ar
    have product:=mul_dvd_mul lo hi
    have next:(p:R)^(n+1+1)∣β x-((k:R)-(a:R)^2):=by
      rw [pow_succ]
      convert dvd_neg.mpr product using 1
      linear_combination eq
    refine ⟨k-a^2,dvd_sub pk (pa.trans (dvd_pow_self _ (by decide:2≠0))),?_⟩
    obtain ⟨w,hw⟩:=next
    refine ⟨β.symm w,?_⟩
    apply β.injective
    simpa only [map_sub,map_intCast,map_mul,map_pow,map_natCast,Int.cast_sub,Int.cast_pow,β.apply_symm_apply] using hw

/-- A power that vanishes modulo p already forces the element to vanish
modulo p if doubling carries it to its negative square there. -/
theorem nilpotent_seed (β:R≃+*R) (p:ℕ) (k:ℤ) (x:R) (eq:x^2+β x=k)
    (pk:(p:ℤ)∣k) (m:ℕ) (nil:(p:R)∣x^m):(p:R)∣x:=by
  let I:=Ideal.span ({(p:R)}:Set R)
  let π:=Ideal.Quotient.mk I
  have eqI:I=I.map (β:R→+*R):=by simp [I,Ideal.map_span]
  let b:=Ideal.quotientEquiv I I β eqI
  have vanish (r:R) (h:(p:R)∣r):π r=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have knight:π (k:R)=0:=by
    apply vanish
    obtain ⟨v,hv⟩:=pk
    exact ⟨(v:R),by rw [hv,Int.cast_mul,Int.cast_natCast]⟩
  have law:(π x)^2+b (π x)=0:=by
    change (π x)^2+π (β x)=0
    rw [←map_pow,←map_add,eq,knight]
  have xx:=nilpotent_doubling b (π x) law ⟨m,by rw [←map_pow];exact vanish _ nil⟩
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp xx)

#print axioms nilpotent_seed
#print axioms nilpotent_doubling
#print axioms scalar_lifts
end Green33SquareOrder
