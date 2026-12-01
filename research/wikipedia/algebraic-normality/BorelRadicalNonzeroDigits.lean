import BorelRadicalBorrow
import BorelRadicalRounding

/-! Quantitative lower bounds on genuine digits of an irrational radical at each cutoff. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

noncomputable def nonzeroDigits (b : ℕ) (x : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun j => NormalNumber.digitSeq b x j ≠ 0).card

theorem digit_sum_le_count {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, NormalNumber.digitSeq b x j ≤ (b-1)*nonzeroDigits b x N := by
  classical
  let D := (Finset.range N).filter fun j => NormalNumber.digitSeq b x j ≠ 0
  have eq : ∑ j ∈ D, NormalNumber.digitSeq b x j =
      ∑ j ∈ Finset.range N, NormalNumber.digitSeq b x j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn
    simpa [D, hj] using hn
  rw [← eq]
  calc
    _ ≤ ∑ _j ∈ D, (b-1) := by
      apply Finset.sum_le_sum
      intro j _
      have h := Nat.mod_lt ⌊(b : ℝ) ^ (j+1) * Int.fract x⌋₊ (by omega : 0 < b)
      unfold NormalNumber.digitSeq
      omega
    _ = _ := by simp [D, nonzeroDigits, Nat.mul_comm]

theorem digit_mass {b q a d C : ℕ} {x : ℝ} (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (hx : 0 < x) (hi : Irrational x) (ha : (q : ℝ) * x^d = a)
    (hC : (q : ℝ) * d * x^(d-1) ≤ (b : ℝ)^C) (N : ℕ) :
    (b-1)*(N-C) ≤ weight b q *
      (weight b ⌊x⌋₊ + ∑ j ∈ Finset.range N, NormalNumber.digitSeq b x j)^d := by
  by_cases hN : C ≤ N
  · have hpos : 0 < a := by exact_mod_cast (show (0 : ℝ) < a by rw [← ha]; positivity)
    obtain ⟨below, near⟩ := radical_rounding hb hq hd hx hi ha hC N
    have e : (d-1)*N + N = d*N := by rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    have hE : (d-1)*N+C ≤ d*N := by omega
    have h := borrow_lower hb hpos hE below near
    have diff : d*N-((d-1)*N+C) = N-C := by omega
    rw [diff] at h
    calc
      _ ≤ _ := h
      _ ≤ weight b q * weight b ((scaledFloor b x N)^d) := weight_mul hb _ _
      _ ≤ weight b q * (weight b (scaledFloor b x N))^d :=
        Nat.mul_le_mul_left _ (weight_pow hb _ _)
      _ = _ := by rw [prefix_weight hb x hx.le]
  · simp [Nat.sub_eq_zero_of_le (by omega : N ≤ C)]

theorem original {b q a d C : ℕ} {x : ℝ} (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (hx : 0 < x) (hi : AlgebraicNormality.IsIrrationalAlgebraic x) (ha : (q : ℝ) * x^d = a)
    (hC : (q : ℝ) * d * x^(d-1) ≤ (b : ℝ)^C) (N : ℕ) :
    (b-1)*(N-C) ≤ weight b q * (weight b ⌊x⌋₊ + (b-1)*nonzeroDigits b x N)^d := by
  apply (digit_mass hb hq hd hx hi.2 ha hC N).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (digit_sum_le_count hb x N) _) _)

#print axioms AlgebraicNormality.RadicalDigits.digit_sum_le_count
#print axioms AlgebraicNormality.RadicalDigits.digit_mass
#print axioms AlgebraicNormality.RadicalDigits.original

end AlgebraicNormality.RadicalDigits
