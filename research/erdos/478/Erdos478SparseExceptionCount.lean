import Erdos478UniformSparseObstruction

/-! At most a fixed multiple of (B+1)^(t*s+1) primes can annihilate an eligible moment determinant of bounded row height. -/
namespace Erdos478.SparseCoordinates
open Finset ProgressionErasures AffineEndpointSets MultiplicativeErasures PolynomialErasures
open scoped Classical
noncomputable section

theorem sparse_exception_prime_count (s t d T : ℕ) : ∃ C : ℕ,∀ B (P : Finset ℕ),
    (∀ p∈P,p.Prime ∧ SparseException s t d T p B) → P.card≤C*(B+1)^(t*s+1) := by
  obtain ⟨V,C,pos,ht,dv⟩ := uniform_sparse_obstruction s t d T
  refine ⟨2^(t*s)*(2*C),?_⟩
  intro B P all
  let W := weightsBox s B
  let E := Fintype.piFinset (fun _ : Fin t => W)
  have cover : P⊆E.biUnion (fun a => (V a).primeFactors) := by
    intro p hp
    obtain ⟨pr,ex⟩ := all p hp
    obtain ⟨a,row,hb,divides⟩ := dv p B pr ex
    exact mem_biUnion.mpr ⟨a,Fintype.mem_piFinset.mpr (fun i => (mem_weights_height _).mpr (hb i)),
      Nat.mem_primeFactors.mpr ⟨pr,divides,(pos a row).ne'⟩⟩
  have bound (a) (ha : a∈E) : (V a).primeFactors.card≤2*C*(B+1) := by
    by_cases zero : V a=0
    · simp [zero]
    apply (prime_factor_count (Nat.pos_of_ne_zero zero) (ht B a
      (fun i => (mem_weights_height _).mp (Fintype.mem_piFinset.mp ha i)))).trans_eq
    ring
  have box : W.card≤2^s*(B+1)^s := by
    dsimp only [W]
    rw [weightsBox,Fintype.card_piFinset_const,Int.card_Icc,←mul_pow]
    apply Nat.pow_le_pow_left
    omega
  have ec : E.card≤(2^s*(B+1)^s)^t := by
    dsimp only [E]
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left box _
  calc
    _≤(E.biUnion (fun a => (V a).primeFactors)).card := card_le_card cover
    _≤∑ a∈E,(V a).primeFactors.card := card_biUnion_le
    _≤∑ _a∈E,2*C*(B+1) := sum_le_sum bound
    _=E.card*(2*C*(B+1)) := by simp
    _≤(2^s*(B+1)^s)^t*(2*C*(B+1)) := Nat.mul_le_mul_right _ ec
    _=_ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm s t,pow_succ];ring

#print axioms sparse_exception_prime_count
end
end Erdos478.SparseCoordinates
