import Erdos722CyclicMatchProbability
import Mathlib.Tactic

/-! The cost of a conjugated cyclic image match is uniformly bounded by
a constant times one inverse power of the free order per matched point. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem completion_power {N n : ℕ} (room : 2*n≤N) :
    N^n*(N-n).factorial≤2^n*N.factorial := by
  have power : N^n≤2^n*N.descFactorial n := calc
    N^n≤(2*(N+1-n))^n := Nat.pow_le_pow_left (by omega) _
    _≤2^n*N.descFactorial n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
  calc
    _≤(2^n*N.descFactorial n)*(N-n).factorial := Nat.mul_le_mul_right _ power
    _=2^n*((N-n).factorial*N.descFactorial n) := by ac_rfl
    _=_ := by rw [Nat.factorial_mul_descFactorial (by omega : n≤N)]

theorem scaled_match_bound (A B : Finset X) (τ : Perm X) (long : LongCycles τ (A∩B).card)
    (size : A.card=B.card) {k : ℕ} (cap : A.card≤k) (room : 4*k≤Fintype.card X) :
    (labelHits A B τ).card*(Fintype.card X)^A.card≤
      (k.factorial*2^(2*k))*(Fintype.card X).factorial := by
  let N := Fintype.card X
  let n := (A∪B).card
  have small : n≤2*k := (card_union_le A B).trans (by omega)
  have sum : (A\B).card+A.card=n := by
    have h := card_sdiff_add_card_inter A B
    have h' := card_union_add_card_inter A B
    dsimp [n];omega
  have bound := translate_match_bound A B τ long size
  have raw := completion_power (N:=N) (n:=n) (by dsimp [N];omega)
  change (labelHits A B τ).card*N^A.card≤(k.factorial*2^(2*k))*N.factorial
  calc
    _≤A.card.factorial*N^(A\B).card*(N-n).factorial*N^A.card := Nat.mul_le_mul_right _ bound
    _=A.card.factorial*(N^n*(N-n).factorial) := by rw [←sum,pow_add];ac_rfl
    _≤k.factorial*(2^n*N.factorial) := Nat.mul_le_mul (Nat.factorial_le cap) raw
    _≤(k.factorial*2^(2*k))*N.factorial := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))

#print axioms scaled_match_bound
end
end Erdos722.CyclicPacking
