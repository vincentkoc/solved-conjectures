import Erdos478PolynomialCoordinateExceptions
import Erdos478MultiplicativeExceptionalCount

/-! Count the primes across all polynomial coefficient choices and all short relations simultaneously. -/
namespace Erdos478.PolynomialErasures
open Finset AffineEndpointSets MultiplicativeErasures
open scoped Classical
noncomputable section

theorem mem_weights_height {s H : ℕ} (a : Fin s → ℤ) : a∈weightsBox s H ↔ ∀ i,(a i).natAbs≤H := by
  constructor
  · intro ha i
    have range := mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
    omega
  · intro all
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_Icc.mpr (by have := all i;omega)

theorem coordinate_exception_prime_count (s T d : ℕ) : ∃ C : ℕ,∀ H B (P : Finset ℕ),
    (∀ p∈P,p.Prime ∧ CoordinateException s T d p H B) →
    P.card≤C*(H+1)^(d+1)*(B+1)^(s+1)*(Nat.log 2 H+2) := by
  obtain ⟨V,C,pos,ht,dv⟩ := uniform_coordinate_obstruction s T d
  refine ⟨2^(d+1)*2^s*(2*C),?_⟩
  intro H B P all
  let E := weightsBox (d+1) H ×ˢ weightsBox s B
  have cover : P⊆E.biUnion (fun u => (V u.1 u.2).primeFactors) := by
    intro p hp
    obtain ⟨pr,ex⟩ := all p hp
    obtain ⟨c,a,positive,hc,nz,ha,divides⟩ := dv p H B pr ex
    exact mem_biUnion.mpr ⟨(c,a),mem_product.mpr ⟨(mem_weights_height _).mpr hc,(mem_weights_height _).mpr ha⟩,
      Nat.mem_primeFactors.mpr ⟨pr,divides,(pos c a positive nz).ne'⟩⟩
  have bit : H≤2^(Nat.log 2 H+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) H).le
  have bound (u) (hu : u∈E) :
      (V u.1 u.2).primeFactors.card≤2*C*(B+1)*(Nat.log 2 H+2) := by
    by_cases zero : V u.1 u.2=0
    · simp [zero]
    obtain ⟨hc,ha⟩ := mem_product.mp hu
    have height := ht (Nat.log 2 H+1) B u.1 u.2
      (fun i => ((mem_weights_height _).mp hc i).trans bit) ((mem_weights_height _).mp ha)
    exact (prime_factor_count (Nat.pos_of_ne_zero zero) height).trans_eq (by ring)
  have box (k t : ℕ) : (weightsBox k t).card≤2^k*(t+1)^k := by
    rw [weightsBox,Fintype.card_piFinset_const,Int.card_Icc,←mul_pow]
    apply Nat.pow_le_pow_left
    omega
  calc
    _≤(E.biUnion (fun u => (V u.1 u.2).primeFactors)).card := card_le_card cover
    _≤∑ u∈E,(V u.1 u.2).primeFactors.card := card_biUnion_le
    _≤∑ _u∈E,2*C*(B+1)*(Nat.log 2 H+2) := sum_le_sum bound
    _=E.card*(2*C*(B+1)*(Nat.log 2 H+2)) := by simp
    _≤(2^(d+1)*(H+1)^(d+1))*(2^s*(B+1)^s)*(2*C*(B+1)*(Nat.log 2 H+2)) := by
      rw [show E.card=(weightsBox (d+1) H).card*(weightsBox s B).card from card_product ..]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (box _ _) (box _ _))
    _=_ := by rw [pow_succ (B+1)];ring

#print axioms mem_weights_height
#print axioms coordinate_exception_prime_count
end
end Erdos478.PolynomialErasures
