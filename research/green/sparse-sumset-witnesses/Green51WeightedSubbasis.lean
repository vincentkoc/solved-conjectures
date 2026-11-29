import Green51ThinnedDirectionProbability
import Green51RepairingMissingSums

/-! # Extracting a subbasis at the cost of its sampled size and missing sums -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green35SidonRounding
open scoped Classical Pointwise
namespace Green51SparseExtraction

theorem expected_holes {n : ℕ} (A D : Finset (Cube n)) (p : Cube n → ℝ) :
    expect A p (fun B => ((D\(B+B)).card:ℝ))=∑ z∈D,failure A p z := by
  have count (B : Finset (Cube n)) : ((D\(B+B)).card:ℝ)=∑ z∈D,if z∉B+B then (1:ℝ) else 0 := by
    have same : D.filter (fun z => z∉B+B)=D\(B+B) := by ext;simp
    simp only [sum_boole,same]
  simpa only [count,failure] using expect_sum A p D (fun z B => if z∉B+B then (1:ℝ) else 0)

theorem weighted_subbasis {n : ℕ} (A D : Finset (Cube n)) (cover : D⊆A+A)
    (p : Cube n → ℝ) (hp : ∀ x∈A,p x ∈ Set.Icc 0 1) :
    ∃ C ⊆ A,D⊆C+C ∧ (C.card:ℝ) ≤ (∑ x∈A,p x)+2*∑ z∈D,failure A p z := by
  let cost (B : Finset (Cube n)) : ℝ := B.card+2*((D\(B+B)).card:ℝ)
  have formula : expect A p cost=(∑ x∈A,p x)+2*∑ z∈D,failure A p z := by
    change expect A p (fun B => (B.card:ℝ)+2*((D\(B+B)).card:ℝ))=_
    rw [expect_add,mean_cardinality,expect_const_mul,expected_holes]
  obtain ⟨B,inc,low⟩ := small_sample A p hp cost
  obtain ⟨C,inA,cov,sz⟩ := repair_missing A B D inc cover
  refine ⟨C,inA,cov,?_⟩
  exact (show (C.card:ℝ) ≤ cost B by dsimp [cost];exact_mod_cast sz).trans (low.trans_eq formula)

end Green51SparseExtraction

#print axioms Green51SparseExtraction.expected_holes
#print axioms Green51SparseExtraction.weighted_subbasis
