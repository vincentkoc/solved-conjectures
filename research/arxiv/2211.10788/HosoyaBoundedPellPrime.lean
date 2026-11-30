import HosoyaSmallNonresiduePrime
import HosoyaSimultaneousNonresidues
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A polynomial bound for a simultaneous quadratic nonresidue prime outside a prescribed modulus. -/
namespace HosoyaQuadraticWitness

theorem bounded_double_nonresidue {A B H : ℕ} (ha : ¬IsSquare A) (hb : ¬IsSquare B)
    (hd : ¬IsSquare (A*B)) (hh : 0<H) :
    ∃ q : ℕ, q.Prime ∧ q≤normBound (A*B) (8*(A*B)*H) ∧ ¬q∣8*(A*B)*H ∧
      ¬IsSquare (A:ZMod q) ∧ ¬IsSquare (B:ZMod q) := by
  have ap : 0<A := Nat.pos_of_ne_zero (fun h => ha (h ▸ IsSquare.zero))
  have bp : 0<B := Nat.pos_of_ne_zero (fun h => hb (h ▸ IsSquare.zero))
  let W := 8*(A*B)*H
  obtain ⟨M,r,_,hM,hr,hclass⟩ :=
    Arxiv.«2211.10788».PrimeObstruction.two_nonsquares_prime_progression ha hb
  obtain ⟨p,large,pr,progression⟩ := Nat.forall_exists_prime_gt_and_modEq W hM.ne' hr
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨_,hA,hB⟩ := hclass p pr progression
  have neg {C : ℕ} (hc : ¬IsSquare (C:ZMod p)) : jacobiSym C p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hc
  obtain ⟨q,qp,len,cop,qa,qb⟩ := shrink_prime ap bp hd (show 0<W by dsimp [W]; positivity)
    (dvd_mul_right _ H) large pr (neg hA) (neg hB)
  let : Fact q.Prime := ⟨qp⟩
  exact ⟨q,qp,len,cop,by simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp qa),
    by simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp qb)⟩

#print axioms bounded_double_nonresidue
end HosoyaQuadraticWitness
