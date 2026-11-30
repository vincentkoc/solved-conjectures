import GowersLongPermutationClasses
import GowersLongCyclicWordBox

/-! # A finite factorial certificate for the original three-halves bound -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

theorem size_obstruction {L N : ℕ} (h : L^3 ≤ maximalLength N) (h' : N < L^2) :
    Real.sqrt N ^ 3 < maximalLength N := by
  have pos := Real.sqrt_nonneg (N : ℝ)
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hn : (N:ℝ) < (L:ℝ)^2 := by exact_mod_cast h'
  have hl : Real.sqrt N < L := by
    apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt hn) (by simpa only [hs] using pow_le_pow_left₀ (Nat.cast_nonneg L) bad 2)
  exact (pow_lt_pow_left₀ hl pos (by decide : (3:ℕ) ≠ 0)).trans_le (by exact_mod_cast h)

noncomputable def typeModulus {A B : Type*} [LinearOrder B] {k : ℕ}
    (t : A → Fin 3 → B) (v : Fin k → A) :=
  ∏ j, (wordClass (fun i => t (v i) j)).card

theorem permuted_word_bound {A B : Type*} [LinearOrder A] [LinearOrder B] {k : ℕ}
    (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b)) (v : Fin k → A) :
    (wordClass v).card^3 ≤ maximalLength (typeModulus t v) := by
  have h := word_projection_bound t ht (wordClass v)
  simpa only [class_projection,typeModulus] using h

private theorem compare_counts {C M F N D : ℕ} (hf : 0 < F)
    (hC : C*M=F) (hN : N*D=F^3) (hD : F*M^2<D) : N<C^2 := by
  by_contra! small
  have a : F^2 * D ≤ F^3*M^2 := calc
    F^2 * D = C^2 * (M^2 * D) := by rw [← hC];ring
    _ ≤ N*(M^2*D) := Nat.mul_le_mul_right _ small
    _ = F^3 * M^2 := by rw [← hN];ring
  have b : F^2*(F*M^2) < F^2*D := Nat.mul_lt_mul_of_pos_left hD (pow_pos hf _)
  nlinarith only [a,b]

/-- A strict inequality involving just the multiplicities of a word and those of
its coordinate words produces a specific counterexample size. -/
theorem factorial_obstruction {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A]
    [LinearOrder B] {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (v : Fin k → A)
    (h : k.factorial * multiplicityFactor v ^ 2 <
      ∏ j, multiplicityFactor (fun i => t (v i) j)) :
    Real.sqrt (typeModulus t v) ^ 3 < maximalLength (typeModulus t v) := by
  apply size_obstruction (permuted_word_bound t ht v)
  apply compare_counts (Nat.factorial_pos k) (class_count v) _ h
  unfold typeModulus
  rw [← prod_mul_distrib]
  simp_rw [class_count]
  simp

theorem original_implies_factorial : (type_of% Arxiv.«1609.08688».maximalLength_le_strong) →
    ∀ {m n k : ℕ} (t : Fin m → Fin 3 → Fin n), (∀ a b, a < b → lt₂ (t a) (t b)) →
    ∀ v : Fin k → Fin m, (∏ j, multiplicityFactor (fun i => t (v i) j)) ≤
      k.factorial * multiplicityFactor v ^ 2 := by
  intro strong m n k t ht v
  exact le_of_not_gt (fun h => (not_lt_of_ge (strong _)) (factorial_obstruction t ht v h))

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.size_obstruction
#print axioms Arxiv.«1609.08688».TypeClasses.permuted_word_bound
#print axioms Arxiv.«1609.08688».TypeClasses.factorial_obstruction
#print axioms Arxiv.«1609.08688».TypeClasses.original_implies_factorial
