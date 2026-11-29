import CunninghamPrimeSieveBlocks

/-! Bonferroni bounds for a product of independent survival probabilities.
The exact product retains the logarithmic exponent of a prime sieve. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset BrunBlocks
open scoped Classical
noncomputable section

private def partialMass (Q : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ Q.powerset, if T.card ≤ n then (-1:ℝ)^T.card * ∏ q∈T,u q else 0

private theorem partial_zero (Q : Finset ℕ) (u : ℕ → ℝ) : partialMass Q u 0=1 := by
  classical
  simp [partialMass]

private theorem partial_insert (Q : Finset ℕ) {p : ℕ} (out : p∉Q) (u : ℕ → ℝ) (n : ℕ) :
    partialMass (insert p Q) u (n+1) =
      partialMass Q u (n+1) - u p * partialMass Q u n := by
  classical
  rw [partialMass, sum_powerset_insert out, partialMass, partialMass, mul_sum]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl
  intro T ht
  have h : p ∉ T := fun hp => out (mem_powerset.mp ht hp)
  rw [card_insert_of_notMem h,prod_insert h,pow_succ]
  by_cases le : T.card ≤ n <;> simp [le]
  ring

private theorem partial_bracket (Q : Finset ℕ) (u : ℕ → ℝ)
    (prob : ∀ p∈Q, 0 ≤ u p ∧ u p ≤ 1) (r : ℕ) :
    (∏ p ∈ Q, (1-u p)) ≤ partialMass Q u (2*r) ∧
    partialMass Q u (2*r+1) ≤ ∏ p ∈ Q, (1-u p) := by
  classical
  induction Q using Finset.induction generalizing r with
  | empty => simp [partialMass]
  | @insert p Q out ih =>
    have pr := prob p (mem_insert_self ..)
    have old (q) (h : q∈Q) := prob q (mem_insert_of_mem h)
    rw [prod_insert out]
    constructor
    · cases r with
      | zero =>
        simp only [Nat.mul_zero, partial_zero]
        have h := prod_le_one (s:=insert p Q) (f:=fun q => 1-u q)
          (fun q h => sub_nonneg.mpr (prob q h).2) (fun q h => by linarith [(prob q h).1])
        rwa [prod_insert out] at h
      | succ r =>
        rw [show 2*(r+1)=2*r+1+1 by omega, partial_insert Q out]
        have upper := (ih old (r+1)).1
        rw [show 2*(r+1)=2*r+1+1 by omega] at upper
        have lower := mul_le_mul_of_nonneg_left (ih old r).2 pr.1
        linarith only [upper,lower]
    · rw [partial_insert Q out]
      have lower := (ih old r).2
      have upper := mul_le_mul_of_nonneg_left (ih old r).1 pr.1
      linarith only [upper,lower]

private theorem partial_block (Q : Finset ℕ) (u : ℕ → ℝ) (r : ℕ)
    : partialMass Q u (2*r) = loc Q r false (fun T => ∏ q∈T,u q) := by
  classical
  have eq : selected Q r false = Q.powerset.filter (fun T => T.card ≤ 2*r) := by
    ext T
    simp only [selected, Bool.false_eq_true, if_false, mem_biUnion, mem_range, mem_powersetCard,
      mem_filter, mem_powerset]
    constructor
    · rintro ⟨j,lj,sub,rfl⟩
      exact ⟨sub,by omega⟩
    · rintro ⟨sub,le⟩
      exact ⟨_,by omega,sub,rfl⟩
  simp only [loc, eq, sum_filter, BrunBlocks.sign, Bool.false_eq_true, if_false, partialMass]

theorem survival_le_block (Q : Finset ℕ) (u : ℕ → ℝ) (r : ℕ)
    (prob : ∀ p∈Q, 0 ≤ u p ∧ u p ≤ 1) :
    (∏ p ∈ Q, (1-u p)) ≤ loc Q r false (fun T => ∏ q∈T,u q) :=
  (partial_block Q u r) ▸ (partial_bracket Q u prob r).1

theorem block_gap (Q : Finset ℕ) (u : ℕ → ℝ) (r : ℕ)
    (prob : ∀ p∈Q, 0 ≤ u p ∧ u p ≤ 1) :
    loc Q r false (fun T => ∏ q∈T,u q) - loc Q r true (fun T => ∏ q∈T,u q) ≤
      ∏ p∈Q,(1-u p) := by
  rw [←partial_block]
  have more := (partial_bracket Q u prob r).2
  simp only [partialMass] at more ⊢
  simp only [loc, selected, BrunBlocks.sign, if_true, one_mul, powersetCard_eq_filter, sum_filter]
  rw [←sum_sub_distrib]
  convert more using 1
  apply sum_congr rfl
  intro T _
  by_cases lo : T.card ≤ 2*r
  · simp [lo,show T.card ≠ 2*r+1 by omega,show T.card ≤ 2*r+1 by omega]
  · by_cases eq : T.card=2*r+1
    · simp [eq,pow_add,pow_mul]
    · simp [lo,eq,show ¬T.card ≤ 2*r+1 by omega]

theorem product_complement {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (prob : ∀ p∈s, 0 ≤ u p ∧ u p ≤ 1) :
    1-(∑ p∈s,u p) ≤ ∏ p∈s,(1-u p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s out ih =>
    have old (q) (h : q ∈ s) := prob q (mem_insert_of_mem h)
    have pr := prob p (mem_insert_self ..)
    rw [prod_insert out,sum_insert out]
    have h := mul_le_mul_of_nonneg_left (ih old) (sub_nonneg.mpr pr.2)
    have cross := mul_nonneg pr.1 (sum_nonneg fun q h => (old q h).1)
    linarith only [h,cross]

#print axioms survival_le_block
#print axioms block_gap
end
end CunninghamChain.PrimeModulusSieve
