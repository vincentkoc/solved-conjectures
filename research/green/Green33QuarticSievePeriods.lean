import Green33QuarticGapProgressions
import Green33PrimeDensitySieve

/-! Every signed gap in a fixed range, including minus one and minus two,
has a suitably thin finite sieve period in the square-root parameter. -/
namespace Green33SquareRootSieve
open Finset Green33OrderSieve Green33AbelianDefect

def quarticPrime (a j p:ℕ):Prop:=p.Prime ∧ Odd p ∧ ∃ x:ZMod p,(a:ZMod p)^2*x^4+2=j

private theorem scale_fourth {p a:ℕ} [Fact p.Prime] (ap:0 < a) (lt:a < p) {c:ZMod p}
    (den:∃ y:ZMod p,y^4=(a:ZMod p)^2) (num:∃ z:ZMod p,z^4=c) :
    ∃ x:ZMod p,(a:ZMod p)^2*x^4=c := by
  have nz:(a:ZMod p)≠0:=by
    intro eq
    have dv:=(ZMod.natCast_eq_zero_iff ..).mp eq
    exact (not_le_of_gt lt) (Nat.le_of_dvd ap dv)
  obtain ⟨y,hy⟩:=den
  obtain ⟨z,hz⟩:=num
  have yn:y≠0:=by rintro rfl;exact pow_ne_zero 2 nz (hy.symm.trans (by norm_num))
  exact ⟨z/y,by rw [←hy,div_pow,←hz];field_simp⟩


/-- The gap is j−2. Use p = 3 mod 8 for minus two and p = 1 mod 8 for
minus one. Nonnegative gaps share a progression of primes minus one modulo
8(H+2)!. Each progression gives finite products of arbitrarily small totient ratio. -/
theorem quartic_period (H a j:ℕ) (ap:0 < a) (small:j ≤ H+2) {δ:ℝ} (pos:0 < δ) :
    ∃ S:Finset ℕ,(∀ p∈S,quarticPrime a j p) ∧ ((period S).totient:ℝ) ≤ δ*period S := by
  rcases j with _|j
  · obtain ⟨S,ok,thin⟩:=sparse_period_above (M:=8) 3 a (by decide) pos
    refine ⟨S,fun p hp=>?_,thin⟩
    obtain ⟨pr,red,lt⟩:=ok p hp
    have m8:p%8=3:=red
    haveI:Fact p.Prime:=⟨pr⟩
    obtain ⟨x,hx⟩:=scale_fourth ap lt (fourth_of_square (by omega) (IsSquare.sq (a:ZMod p)))
      (fourth_of_square (by omega) ((ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr (Or.inr m8)))
    exact ⟨pr,Nat.odd_iff.mpr (by omega),x,by rw [hx];norm_num⟩
  rcases j with _|j
  · haveI:NeZero (splitMod a):=⟨(Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'⟩
    obtain ⟨S,ok,thin⟩:=sparse_period_above (M:=splitMod a) 1 a (by simpa using (isUnit_one : IsUnit (1:ZMod (splitMod a)))) pos
    refine ⟨S,fun p hp=>?_,thin⟩
    obtain ⟨pr,red,lt⟩:=ok p hp
    have m8:p%8=1:=red.of_dvd (dvd_mul_right ..)
    haveI:Fact p.Prime:=⟨pr⟩
    have sa:=bounded_roots pr red (a+2) le_rfl
    rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right] at sa
    obtain ⟨y,hy⟩:=sa
    have scale:∃ y:ZMod p,y^4=(a:ZMod p)^2:=⟨y,by rw [hy];ring⟩
    obtain ⟨x,hx⟩:=scale_fourth ap lt scale (fourth_neg_one m8)
    exact ⟨pr,Nat.odd_iff.mpr (by omega),x,by rw [hx];norm_num⟩
  let M:=splitMod H
  have mp:0 < M:=Nat.mul_pos (by decide) (Nat.factorial_pos _)
  haveI:NeZero M:=⟨mp.ne'⟩
  have eq:(↑(M-1:ℕ):ZMod M)= -1 := by rw [Nat.cast_sub mp,Nat.cast_one,ZMod.natCast_self];ring
  have unit:IsUnit (↑(M-1:ℕ):ZMod M):=eq ▸ isUnit_one.neg
  obtain ⟨S,ok,thin⟩:=sparse_period_above (M:=M) (M-1) a unit pos
  refine ⟨S,fun p hp=>?_,thin⟩
  obtain ⟨pr,red,lt⟩:=ok p hp
  have dv:M∣p+1 := by
    apply (ZMod.natCast_eq_zero_iff (p+1) M).mp
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr red,eq];ring
  have mod8:8∣p+1:=dvd_trans (dvd_mul_right ..) dv
  haveI:Fact p.Prime:=⟨pr⟩
  obtain ⟨x,hx⟩:=scale_fourth ap lt (fourth_of_square (by omega) (IsSquare.sq (a:ZMod p)))
    (fourth_bounded pr dv (j:=j) (by omega))
  exact ⟨pr,Nat.odd_iff.mpr (by omega),x,by rw [hx];push_cast;ring⟩

#print axioms quartic_period
end Green33SquareRootSieve
