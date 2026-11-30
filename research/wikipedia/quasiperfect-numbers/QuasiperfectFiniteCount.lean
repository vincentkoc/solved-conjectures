import QuasiperfectCanonicalCoverage

/-! # Finite quasiperfect counts from the cofactor estimate -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

open Classical in
/-- The actual quasiperfect numbers up to and including X. -/
noncomputable def quasiperfects (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter Quasiperfect

theorem finite_count (T k D : ℕ) (hT : 0 < T) (hk : 0 < k) (hD : 0 < D)
    (hscale : (2*T)*D^2 ≤ T^(2*k))
    (ht : 2^(2^(3*(8*k*k+1))) ≤ T)
    (hτ : ∀ a : ℕ, 0 < a → a ≤ (T^(4*k))^4 → a.divisors.card ≤ T) :
    ((quasiperfects ((T^(4*k))^2)).card : ℝ) ≤
      T^(2*k) + (T:ℝ)*((T:ℝ)^(4*k)*(2/(D:ℝ)^2) + T^(2*k)*((T+1)*T)) := by
  classical
  let Y := T^(2*k)
  let M := T^(4*k)
  let E := carrierSet T k D
  have hlM : 0 < M := pow_pos hT _
  have hMM : M^2 ≤ M^4 := Nat.pow_le_pow_right hlM (by decide)
  have cover : quasiperfects (M^2) ⊆ Icc 1 Y ∪ cofactorSquares M E := by
    intro n hn
    obtain ⟨hi,hq⟩ := mem_filter.mp hn
    obtain ⟨hp,hnM⟩ := mem_Icc.mp hi
    by_cases hnY : n ≤ Y
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp,hnY⟩)
    apply mem_union_right _
    apply canonical_coverage hq hT (by omega) hnM
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hτ n hp (hnM.trans hMM)))) hscale
  have hE : E ⊆ Icc D M := by
    intro e he
    obtain ⟨d,_,hed⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hed).1
  have hdiv (e : ℕ) (he : e ∈ E) : (σ 1 (e^2)).divisors.card ≤ T := by
    have h := mem_Icc.mp (hE he)
    apply hτ
    · exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (hD.trans_le h.1).ne')
    · calc
        _ ≤ (e^2)^(1+1) := ArithmeticFunction.sigma_le_pow_succ 1 _
        _ = e^4 := by ring
        _ ≤ _ := Nat.pow_le_pow_left h.2 _
  have summ := aggregate_count M D M T E hD hE hdiv
  have hsize := carrier_count T k D hk hD ht
  have hc : (quasiperfects (M^2)).card ≤ Y+(cofactorSquares M E).card := by
    simpa using (card_le_card cover).trans (card_union_le _ _)
  calc
    _ ≤ (Y:ℝ)+(cofactorSquares M E).card := by exact_mod_cast hc
    _ ≤ (Y:ℝ)+(T:ℝ)*((M:ℝ)*(2/(D:ℝ)^2)+E.card) := by linarith only [summ]
    _ ≤ _ := by
      dsimp [M,Y,E]
      push_cast
      gcongr
      exact_mod_cast hsize

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.finite_count
