import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! Distinct second digits give distinct units modulo the square of an
auxiliary prime, with first digit one. -/

namespace Erdos478.PrimeLengthSieve
noncomputable section

def primeDigitRep (q : ℕ) (a : ZMod q) := 1+q*a.val

theorem digit_rep_lt {q : ℕ} [hp : Fact q.Prime] (a : ZMod q) :
    primeDigitRep q a < q^2 := by
  have le := Nat.succ_le_of_lt a.val_lt
  have scaled := Nat.mul_le_mul_left q le
  unfold primeDigitRep
  have := hp.out.one_lt
  nlinarith

theorem digit_rep_coprime {q : ℕ} (a : ZMod q) : (primeDigitRep q a).Coprime (q^2) := by
  apply Nat.Coprime.pow_right
  rw [primeDigitRep,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left q

def primeDigitUnit (q : ℕ) (a : ZMod q) : (ZMod (q^2))ˣ :=
  ZMod.unitOfCoprime (primeDigitRep q a) (digit_rep_coprime a)

theorem digit_unit_val {q : ℕ} [Fact q.Prime] (a : ZMod q) :
    ((primeDigitUnit q a : (ZMod (q^2))ˣ) : ZMod (q^2)).val=primeDigitRep q a := by
  rw [primeDigitUnit,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt (digit_rep_lt a)]

theorem digit_unit_injective {q : ℕ} [hp : Fact q.Prime] : Function.Injective (primeDigitUnit q) := by
  intro a b eq
  have vv := congrArg (fun u : (ZMod (q^2))ˣ => (u:ZMod (q^2)).val) eq
  change ((primeDigitUnit q a : (ZMod (q^2))ˣ) : ZMod (q^2)).val =
    ((primeDigitUnit q b : (ZMod (q^2))ˣ) : ZMod (q^2)).val at vv
  rw [digit_unit_val,digit_unit_val,primeDigitRep,primeDigitRep] at vv
  exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_left_cancel vv))

theorem recover_prime_digit {q k : ℕ} [hp : Fact q.Prime] (a : ZMod q)
    (res : k%(q^2)=primeDigitRep q a) : k%q=1 ∧ ((k/q:ℕ):ZMod q)=a := by
  let j := k/(q^2)
  have eq : k=1+q*(a.val+q*j) := by
    calc
      k=q^2*j+k%(q^2) := (Nat.div_add_mod k (q^2)).symm
      _=1+q*(a.val+q*j) := by rw [res,primeDigitRep]; ring
  constructor
  · rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp.out.one_lt]
  · rw [eq,Nat.add_mul_div_left _ _ hp.out.pos,Nat.div_eq_of_lt hp.out.one_lt,zero_add]
    push_cast
    simp

#print axioms primeDigitRep
#print axioms digit_rep_lt
#print axioms digit_rep_coprime
#print axioms primeDigitUnit
#print axioms digit_unit_val
#print axioms digit_unit_injective
#print axioms recover_prime_digit
end
end Erdos478.PrimeLengthSieve
