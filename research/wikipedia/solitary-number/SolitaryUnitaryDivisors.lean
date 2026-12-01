import SolitaryAbundancyProduct
import SolitaryClosedPairs

/-! Recovering a unitary divisor from a completed collection of Euler factors. -/
open Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

def part (n : ℕ) (U : Finset ℕ) : ℕ := ∏ p ∈ U,p^n.factorization p

theorem part_pos {n : ℕ} {U : Finset ℕ} (sub : U ⊆ n.primeFactors) : 0 < part n U :=
  prod_pos (fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (sub hp)).pos _)

theorem unitary_part {n : ℕ} (hn : n ≠ 0) {U : Finset ℕ} (sub : U ⊆ n.primeFactors) :
    ∃ v : ℕ, n=part n U*v ∧ (part n U).Coprime v := by
  refine ⟨part n (n.primeFactors\U),?_,?_⟩
  · unfold part
    rw [mul_comm,prod_sdiff sub,← Nat.prod_primeFactors_pow_factorization hn]
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (sub hp))
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).mpr (by
        intro eq
        exact (mem_sdiff.mp hq).2 (eq ▸ hp))
    exact (cop.pow_left _).pow_right _

theorem part_product {n : ℕ} {U : Finset ℕ} (sub : U ⊆ n.primeFactors) :
    (σ 1 (part n U) : ℚ)*tailProduct U =
      (part n U : ℚ)*tailProduct (U.image (powerEvent n)) := by
  have sigma : σ 1 (part n U)=∏ p ∈ U,localSum n p := by
    unfold part
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod]
    · apply prod_congr rfl
      intro p hp
      exact ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (sub hp))
    · intro p hp q hq ne
      exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (sub hp))
        (Nat.prime_of_mem_primeFactors (sub hq))).mpr ne).pow_left _).pow_right _
  unfold tailProduct
  rw [sigma,part,Nat.cast_prod,Nat.cast_prod,prod_image (fun _ h _ h' eq => event_inj n (sub h) (sub h') eq),
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  simpa only [Nat.cast_pow] using local_factor n p (sub hp)

theorem exact_part {n A B : ℕ} {U : Finset ℕ} (sub : U ⊆ n.primeFactors)
    (eq : (A : ℚ)*tailProduct U=(B : ℚ)*tailProduct (U.image (powerEvent n))) :
    A*part n U=B*σ 1 (part n U) := by
  have rel := part_product sub
  have nz := (positive_tail (fun p hp => (Nat.prime_of_mem_primeFactors (sub hp)).one_lt)).ne'
  apply (Nat.cast_inj (R := ℚ)).mp
  simp only [Nat.cast_mul]
  apply mul_right_cancel₀ nz
  linear_combination (part n U : ℚ)*eq-(B : ℚ)*rel

theorem part_le_prefix {n : ℕ} {U S : Finset ℕ} (sub : U ⊆ n.primeFactors)
    (inc : U.image (powerEvent n) ⊆ S) (pos : ∀ v ∈ S, 0 < v) :
    part n U ≤ ∏ v ∈ S,v := by
  calc
    part n U ≤ ∏ p ∈ U,powerEvent n p :=
      prod_le_prod' (fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (sub hp)).pos
        (Nat.le_succ _))
    _ = ∏ v ∈ U.image (powerEvent n), v :=
      (prod_image (f := fun v : ℕ => v) (fun _ h _ h' eq => event_inj n (sub h) (sub h') eq)).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le' inc (fun v hv _ => pos v hv)

#print axioms SolitaryNumber.ClubHeight.unitary_part
#print axioms SolitaryNumber.ClubHeight.exact_part
#print axioms SolitaryNumber.ClubHeight.part_le_prefix
end SolitaryNumber.ClubHeight
