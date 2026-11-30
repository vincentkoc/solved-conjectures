import HosoyaSmallQuadraticNorm
import HosoyaNormPrimeDescent

/-! Descent from any sufficiently large double nonresidue prime to a bounded one. -/
namespace HosoyaQuadraticWitness

theorem shrink_prime {A B W p : ℕ} (ap : 0<A) (bp : 0<B) (ns : ¬IsSquare (A*B))
    (wp : 0<W) (mult : 8*(A*B)∣W) (large : W<p) (pr : p.Prime)
    (negA : jacobiSym A p = -1) (negB : jacobiSym B p = -1) :
    ∃ q : ℕ, q.Prime ∧ q≤normBound (A*B) W ∧ ¬q∣W ∧
      jacobiSym A q = -1 ∧ jacobiSym B q = -1 := by
  let : Fact p.Prime := ⟨pr⟩
  have cop := (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wp large)).symm
  have pos : jacobiSym (A*B:ℕ) p = 1 := by rw [Nat.cast_mul,jacobiSym.mul_left,negA,negB];decide
  have square : IsSquare (((A*B:ℕ):ℤ):ZMod p) := by
    by_contra no
    have h := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr no
    omega
  obtain ⟨z,hz⟩ := square
  have root : (z.val:ℤ)^2 ≡ ((A*B:ℕ):ℤ) [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast at hz ⊢
    simpa only [ZMod.natCast_zmod_val,pow_two] using hz.symm
  obtain ⟨N,np,bound,cong,rep⟩ := small_norm ns wp pr cop root
  have co : N.Coprime W := cong.gcd_eq.trans cop.symm
  have dwa : 4*A∣W := (show 4*A∣8*(A*B) from ⟨2*B,by ring⟩).trans mult
  have dwb : B∣W := (show B∣8*(A*B) from ⟨8*A,by ring⟩).trans mult
  have two : 2∣W := (show 2∣8*(A*B) from ⟨4*(A*B),by ring⟩).trans mult
  have pOdd : Odd p := pr.odd_of_ne_two (by
    have := Nat.le_of_dvd wp mult
    have := Nat.mul_pos ap bp
    omega)
  have nOdd : Odd N := by
    have := (show N % 2 = p % 2 from Nat.ModEq.of_dvd two cong)
    exact Nat.odd_iff.mpr (this.trans (Nat.odd_iff.mp pOdd))
  have per := (show N % (4*A) = p % (4*A) from Nat.ModEq.of_dvd dwa cong)
  have neg : jacobiSym A N = -1 := by
    rw [jacobiSym.mod_right' A nOdd,per,←jacobiSym.mod_right' A pOdd,negA]
  obtain ⟨q,qd,qp,qa,qb⟩ := norm_prime_descent pr negB N np (co.coprime_dvd_right dwb) neg rep
  have unit := co.coprime_dvd_left qd
  exact ⟨q,qp,(Nat.le_of_dvd np qd).trans bound,qp.coprime_iff_not_dvd.mp unit,qa,qb⟩

#print axioms shrink_prime
end HosoyaQuadraticWitness
