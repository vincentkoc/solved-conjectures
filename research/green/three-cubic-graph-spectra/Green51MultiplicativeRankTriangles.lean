import Green51ClosedDyadicCorrelations
import Green51TripleCubicRankArithmetic

/-! # multiplicative triangle inequalities persist under common truncation -/

open scoped Pointwise

namespace Green51TripleCubicSpectra

def MultiplicativeTriangle (x y z : ℝ) : Prop := y*z ≤ x ∧ x*z ≤ y ∧ x*y ≤ z

theorem triangle_iff {a b c : ℕ} : Triangle a b c ↔ MultiplicativeTriangle (weight a) (weight b) (weight c) := by
  have mul (s t : ℕ) : weight s*weight t=weight (s+t) := by simp [weight,pow_add,div_mul_div_comm,mul_comm]
  simp only [Triangle,MultiplicativeTriangle,mul,monotone_iff]

theorem clipped_product {y z x e : ℝ} (original : y*z ≤ x)
    (yb : y ≤ 1) (zb : z ≤ 1) (en : 0 ≤ e) (eb : e ≤ 1) :
    max y e*max z e ≤ max x e := by
  rcases le_total y e with h|h
  · rw [max_eq_right h]
    exact (mul_le_of_le_one_right en (max_le zb eb)).trans (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total z e with k|k
    · rw [max_eq_right k]
      exact (mul_le_of_le_one_left en yb).trans (le_max_right _ _)
    · rw [max_eq_left k]
      exact original.trans (le_max_left _ _)

theorem clipped_triangle {x y z : ℝ} (hx : x∈Weights) (hy : y∈Weights) (hz : z∈Weights)
    (rel : MultiplicativeTriangle x y z) (n : ℕ) :
    ∃ a b c : ℕ,a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ Triangle a b c ∧
      weight a=max x (weight n) ∧ weight b=max y (weight n) ∧ weight c=max z (weight n) := by
  obtain ⟨a,ha,ea⟩ := truncation hx n
  obtain ⟨b,hb,eb⟩ := truncation hy n
  obtain ⟨c,hc,ec⟩ := truncation hz n
  have h := bounds (x := weight n) (Or.inr ⟨n,rfl⟩)
  refine ⟨a,b,c,ha,hb,hc,?_,ea,eb,ec⟩
  rw [triangle_iff]
  unfold MultiplicativeTriangle
  rw [ea,eb,ec]
  exact ⟨clipped_product rel.1 (bounds hy).2 (bounds hz).2 h.1 h.2,
    clipped_product rel.2.1 (bounds hx).2 (bounds hz).2 h.1 h.2,
    clipped_product rel.2.2 (bounds hx).2 (bounds hy).2 h.1 h.2⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.triangle_iff
#print axioms Green51TripleCubicSpectra.clipped_product
#print axioms Green51TripleCubicSpectra.clipped_triangle
