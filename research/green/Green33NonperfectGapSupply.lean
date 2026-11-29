import Green33QuarticSievePeriods

/-! Square residues on progressions of primes three modulo four. -/
namespace Green33PeriodicDeficit
open Finset Green33OrderSieve Green33AbelianDefect Green33SquareRootSieve
/-- A nonperfect signed gap always has square roots on a reduced
progression consisting of primes three modulo four. -/
theorem nonperfect_period (H j:ℕ) (small:j ≤ H+2) (except:j≠1)
    {δ:ℝ} (pos:0 < δ) :
    ∃ S:Finset ℕ,(∀ p∈S,p.Prime ∧ p%4=3 ∧ ∃ x:ZMod p,x^2+2=j) ∧
      ((period S).totient:ℝ) ≤ δ*period S := by
  rcases j with _|j
  · obtain ⟨S,ok,thin⟩:=sparse_period_class (M:=8) 3 (by decide) pos
    refine ⟨S,fun p hp=>?_,thin⟩
    obtain ⟨pr,red⟩:=ok p hp
    have m:p%8=3:=red
    haveI:Fact p.Prime:=⟨pr⟩
    obtain ⟨x,hx⟩:=(ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr (Or.inr m)
    exact ⟨pr,by omega,x,by rw [pow_two,←hx];ring⟩
  rcases j with _|j
  · exact (except rfl).elim
  let M:=splitMod H
  have mp:0 < M:=Nat.mul_pos (by decide) (Nat.factorial_pos _)
  haveI:NeZero M:=⟨mp.ne'⟩
  have eq:(↑(M-1:ℕ):ZMod M)= -1:=by rw [Nat.cast_sub mp,Nat.cast_one,ZMod.natCast_self];ring
  have unit:IsUnit (↑(M-1:ℕ):ZMod M):=eq ▸ isUnit_one.neg
  obtain ⟨S,ok,thin⟩:=sparse_period_class (M:=M) (M-1) unit pos
  refine ⟨S,fun p hp=>?_,thin⟩
  obtain ⟨pr,red⟩:=ok p hp
  have dv:M∣p+1:=by
    apply (ZMod.natCast_eq_zero_iff (p+1) M).mp
    push_cast;rw [(ZMod.natCast_eq_natCast_iff ..).mpr red,eq];ring
  have mod8:8∣p+1:=dvd_trans (dvd_mul_right ..) dv
  obtain ⟨x,hx⟩:=fourth_bounded pr dv (j:=j) (by omega)
  exact ⟨pr,by omega,x^2,by rw [show (x^2)^2=x^4 by ring,hx];push_cast;ring⟩
#print axioms nonperfect_period
end Green33PeriodicDeficit
