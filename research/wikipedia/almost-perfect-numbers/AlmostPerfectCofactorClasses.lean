import AlmostPerfectSquareShape
import QuasiperfectCofactorResidues

/-! # Cofactor residue classes for the negative unit shift -/

namespace AlmostPerfectNumbers.NegativeShift
open Finset Nat
open scoped ArithmeticFunction.sigma

theorem cofactor_interval (m A N : ℕ) (hm : Odd m) :
    ((range (N+1)).filter (fun f : ℕ ↦ (A:ZMod m)*(f:ZMod m)^2=1)).card ≤
      (N/m+1)*m.divisors.card := by
  let _ : NeZero m := ⟨by intro z; simp [z] at hm⟩
  let B := (-(A:ZMod m)).val
  have cast : (B:ZMod m)=-(A:ZMod m) := ZMod.natCast_zmod_val _
  apply le_trans (b:=((range (N+1)).filter (fun f ↦ m∣B*f^2+1)).card)
  · apply card_le_card
    intro f hf
    obtain ⟨range,eq⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    refine ⟨range,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast
    rw [cast,neg_mul,eq]
    ring
  · exact QuasiperfectNumbers.DivisorSpacing.quadratic_interval_count m B N hm

theorem cofactor_class {e f k n : ℕ} (shape : n=e*f^2) (cop : e.Coprime f)
    (odd : Odd (σ 1 n)) (quot : σ 1 n+1=k*n) :
    Odd (σ 1 e) ∧ (k*e : ZMod (σ 1 e))*(f:ZMod (σ 1 e))^2=1 := by
  have eq : σ 1 n=σ 1 e*σ 1 (f^2) := by
    rw [shape,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right 2)]
  rw [eq,Nat.odd_mul] at odd
  refine ⟨odd.1,?_⟩
  rw [eq,shape] at quot
  have z := congrArg (fun x : ℕ ↦ (x:ZMod (σ 1 e))) quot
  push_cast at z
  simp only [ZMod.natCast_self,zero_mul,zero_add] at z
  linear_combination -z

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.cofactor_interval
#print axioms AlmostPerfectNumbers.NegativeShift.cofactor_class
