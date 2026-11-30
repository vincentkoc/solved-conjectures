import Erdos478GapFrobeniusPeriods
import Erdos478LocalFrobeniusLift

/-! Complete blocks of consecutive factors reduce to the Artin--Schreier
polynomial at every prime characteristic. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Finset
noncomputable section

private theorem falling_range (R : Type*) [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ i ∈ range n, (X-(i:R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right,prod_range_succ,ih]

theorem complete_prime_block {q : ℕ} [hq : Fact q.Prime] :
    descPochhammer (ZMod q) q = X^q-X := by
  classical
  let F : (ZMod q)[X] := X^q-X
  have roots : F.roots=univ.val := by simpa [F] using FiniteField.roots_X_pow_card_sub_X (ZMod q)
  have split : F.Splits := by
    apply splits_iff_card_roots.mpr
    rw [roots,←card_def,card_univ,ZMod.card]
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq _ hq.out.one_lt).symm
  have monic : F.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq.out.one_lt)
  have form := split.eq_prod_roots_of_monic monic
  rw [roots] at form
  rw [falling_range]
  change _=F
  rw [form]
  change (∏ i ∈ range q, (X-(i:(ZMod q)[X])))=∏ a : ZMod q, (X-C a)
  apply prod_bij (fun (i : ℕ) _ => (i:ZMod q))
  · simp
  · intro i hi j hj eq
    have := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] using this
  · intro a _
    exact ⟨a.val,mem_range.mpr a.val_lt,ZMod.natCast_zmod_val a⟩
  · intro i _
    simp

theorem complete_prime_blocks {q : ℕ} [Fact q.Prime] {R : Type*} [Field R] [CharP R q]
    (ι : ZMod q →+* R) (m : ℕ) : descPochhammer R (q*m)=(X^q-X)^m := by
  have oneBlock : descPochhammer R q=X^q-X := by
    simpa using congrArg (Polynomial.map ι) (complete_prime_block (q:=q))
  have zero : (q:R[X])=0 := CharP.cast_eq_zero R[X] q
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,falling_range,prod_range_add,←falling_range,ih,pow_succ]
    apply congrArg ((X^q-X)^m * ·)
    simpa only [Nat.cast_add,Nat.cast_mul,zero,zero_mul,zero_add] using
      (falling_range R q).symm.trans oneBlock

theorem first_prime_remainder {q : ℕ} [Fact q.Prime] {R : Type*} [Field R] [CharP R q]
    (ι : ZMod q →+* R) (m : ℕ) : descPochhammer R (q*m+1)=X*(X^q-X)^m := by
  rw [descPochhammer_succ_right,complete_prime_blocks ι]
  simp [mul_comm]

#print axioms complete_prime_block
#print axioms complete_prime_blocks
#print axioms first_prime_remainder
end
end Erdos478.PrimeLengthSieve
