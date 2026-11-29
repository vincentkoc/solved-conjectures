import CunninghamJonesCubicOddMultiples
import Mathlib.LinearAlgebra.Dimension.Basic

/-! Linear independence forced by a second dyadic orbit on the Jones curve. -/
namespace CunninghamChain.JonesCubicCurve
open WeierstrassCurve.Affine
noncomputable section

private theorem gate_neg {Q : curve.Point} (h : gate Q) : gate (-Q) := by
  cases Q with
  | zero => exact False.elim h
  | some x y ny =>
    obtain ⟨a,b,c,odd,hx,hy⟩ := h
    rw [Point.neg_some]
    exact ⟨a,-b,c,odd,hx,by simp [curve,negY,hy,neg_div]⟩

theorem gate_odd_multiple {Q : curve.Point} (hq : gate Q) {n : ℤ}
    (odd : Odd n) : gate (n • Q) := by
  have step (k : ℕ) : gate ((2*k+1) • Q) := by
    induction k with
    | zero => simpa using hq
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+2 by omega,add_nsmul,two_nsmul]
      exact gate_add_near ih (double_near_of_gate hq)
  have positive {m : ℕ} (od : Odd m) : gate ((m:ℤ) • Q) := by
    obtain ⟨k,rfl⟩ := od
    rw [natCast_zsmul]
    exact step k
  cases n with
  | ofNat m => exact positive ((Int.odd_coe_nat m).mp odd)
  | negSucc m =>
    change gate ((-((m+1:ℕ):ℤ)) • Q)
    rw [neg_zsmul]
    apply gate_neg
    apply positive
    have e : Odd ((m+1:ℕ):ℤ) := odd.neg
    exact_mod_cast e

/-- Every point with odd coordinate denominators and ordinate divisible by eight
is independent of the point (2, 3). -/
theorem independent_of_gate {Q : curve.Point} (hit : gate Q) :
    LinearIndependent ℤ (![P,Q] : Fin 2 → curve.Point) := by
  have descent (s : ℕ) (a b : ℤ) (size : a.natAbs+b.natAbs=s) (rel : a • P+b • Q=0) : a=0 ∧ b=0 := by
    induction s using Nat.strong_induction_on generalizing a b with
    | h s ih =>
      by_cases zero : s=0
      · omega
      obtain ⟨j,hb|hb⟩ := Int.even_or_odd' b
      · obtain ⟨i,ha|ha⟩ := Int.even_or_odd' a
        · subst a;subst b
          have e : (i • P+j • Q)+(i • P+j • Q)=0 := by
            simpa only [two_mul,add_zsmul,add_add_add_comm] using rel
          have smaller : i.natAbs+j.natAbs<s := by
            simp only [Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl] at size
            omega
          obtain ⟨hi,hj⟩ := ih _ smaller i j rfl ((double_zero_iff _).mp e)
          simp [hi,hj]
        · subst a;subst b
          apply False.elim
          apply generator_not_double ((-i) • P+(-j) • Q)
          simp only [two_mul,add_zsmul,one_zsmul] at rel
          simpa only [neg_zsmul] using (show ((-i) • P+(-j) • Q)+((-i) • P+(-j) • Q)=P by
            convert congrArg (fun U : curve.Point => P-U) rel using 1 <;> simp only [neg_zsmul,sub_zero]; abel)
      · have odd : Odd b := ⟨j,hb⟩
        have e : b • Q=(-a) • P := by rw [neg_zsmul];exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
        exact False.elim (orbit_avoids (-a) (e ▸ gate_odd_multiple hit odd))
  apply Fintype.linearIndependent_iff.mpr
  intro c eq k
  rw [Fin.sum_univ_two] at eq
  obtain ⟨h,k'⟩ := descent _ (c 0) (c 1) rfl eq
  fin_cases k
  · exact h
  · exact k'

#print axioms gate_odd_multiple
#print axioms independent_of_gate
end
end CunninghamChain.JonesCubicCurve
