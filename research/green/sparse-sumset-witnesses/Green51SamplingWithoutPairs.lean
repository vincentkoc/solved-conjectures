import Green35SidonSamplingMoments

/-! # Expected cost and exact probability of avoiding disjoint sets of sites -/

open scoped Pointwise

open Finset Green35SidonRounding
open scoped Classical
namespace Green51SparseExtraction

variable {G I : Type*} [DecidableEq G]

theorem expect_on_subsets (A : Finset G) (p : G → ℝ) (f g : Finset G → ℝ)
    (eq : ∀ B ⊆ A,f B=g B) : expect A p f=expect A p g := by
  apply sum_congr rfl
  intro B hB
  rw [eq B (mem_powerset.mp hB)]

theorem mean_cardinality (A : Finset G) (p : G → ℝ) :
    expect A p (fun B => (B.card:ℝ))=∑ x∈A,p x := by
  classical
  have score (B : Finset G) (sub : B ⊆ A) : (B.card:ℝ)=∑ x∈A,marked {x} B := by
    have same : A.filter (fun x => x∈B)=B := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    simp [marked,sum_boole,inter_eq_right.mpr sub]
  rw [expect_on_subsets A p _ _ score,expect_sum]
  apply sum_congr rfl
  intro x hx
  simpa using expect_marked A p (T:={x}) (by simpa using hx)

theorem small_sample (A : Finset G) (p : G → ℝ) (hp : ∀ x∈A,p x ∈ Set.Icc 0 1)
    (score : Finset G → ℝ) : ∃ B ⊆ A,score B ≤ expect A p score := by
  obtain ⟨B,hB,least⟩ := A.powerset.exists_min_image score ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have one : expect A p (fun _ => score B)=score B := by
    simpa only [mul_one,expect_one] using expect_const_mul A p (score B) (fun _ => 1)
  exact ⟨B,mem_powerset.mp hB,one ▸ expect_mono hp (fun C sub => least C (mem_powerset.mpr sub))⟩

theorem avoid_blocks (A : Finset G) (p : G → ℝ) (E : Finset I) (edge : I → Finset G)
    (inside : ∀ e∈E,edge e⊆A) (dis : (E:Set I).PairwiseDisjoint edge) :
    expect A p (fun B => if ∀ e∈E,¬edge e⊆B then 1 else 0)=
      ∏ e∈E,(1-∏ x∈edge e,p x) := by
  classical
  have product (B : Finset G) : (∏ e∈E,(1+(-1)*marked (edge e) B))=
      (if ∀ e∈E,¬edge e⊆B then 1 else 0) := by
    by_cases h : ∀ e∈E,¬edge e⊆B
    · rw [if_pos h]
      exact prod_eq_one fun e he => by simp [marked,h e he]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨e,he,yes⟩ := h
      exact prod_eq_zero he (by simp [marked,yes])
  calc
    _ = expect A p (fun B => ∏ e∈E,(1+(-1)*marked (edge e) B)) :=
      expect_on_subsets A p _ _ fun B _ => (product B).symm
    _ = _ := by simpa only [neg_one_mul,sub_eq_add_neg] using
                  matching_product A p E edge inside dis (fun _ => -1)

end Green51SparseExtraction

#print axioms Green51SparseExtraction.expect_on_subsets
#print axioms Green51SparseExtraction.mean_cardinality
#print axioms Green51SparseExtraction.small_sample
#print axioms Green51SparseExtraction.avoid_blocks
