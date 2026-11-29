import Green51SamplingWithoutPairs
import Green51OrientedSumPairs

/-! # Exact survival probability for a direction under independent label sampling -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green35SidonRounding
open scoped Classical Pointwise
namespace Green51SparseExtraction

noncomputable def failure {n : ℕ} (A : Finset (Cube n)) (p : Cube n → ℝ) (z : Cube n) : ℝ :=
  expect A p (fun B => if z∉B+B then 1 else 0)

theorem exact_nonzero {n : ℕ} (A : Finset (Cube n)) (p : Cube n → ℝ) (z : Cube n)
    (i : Fin n) (zi : z i=1) :
    failure A p z=∏ x∈edgeStarts A z i,(1-p x*p (z+x)) := by
  have law := avoid_blocks A p (edgeStarts A z i) (ends z) (edge_inside A z i) (edge_disjoint A z i zi)
  unfold failure
  refine Eq.trans ?_ (law.trans ?_)
  swap
  · apply prod_congr rfl
    intro x _
    have nz : x≠z+x := by
      intro eq
      have hx := congrFun eq i
      rw [Pi.add_apply,zi] at hx
      have h : (1:ZMod 2) ≠ 0 := by decide
      apply h
      exact add_right_cancel (show 1+x i=0+x i by simpa only [zero_add] using hx.symm)
    simp [ends,nz]
  · apply expect_on_subsets
    intro B sub
    by_cases yes : z∈B+B
    · obtain ⟨x,hx,both⟩ := (edge_detection A B sub z i zi).mp yes
      have ban : ¬∀ x∈edgeStarts A z i,¬ends z x⊆B := fun no => no x hx both
      rw [if_neg (not_not.mpr yes),if_neg ban]
    · have avoid : ∀ x∈edgeStarts A z i,¬ends z x⊆B := fun x hx both =>
        yes ((edge_detection A B sub z i zi).mpr ⟨x,hx,both⟩)
      rw [if_pos yes,if_pos avoid]

theorem exact_zero {n : ℕ} (A : Finset (Cube n)) (p : Cube n → ℝ) :
    failure A p 0=∏ x∈A,(1-p x) := by
  have dis : (A:Set (Cube n)).PairwiseDisjoint (fun x => ({x}:Finset (Cube n))) := by
    intro x _ y _ ne
    simpa using ne
  have law := avoid_blocks A p A (fun x => ({x}:Finset (Cube n))) (fun x hx => singleton_subset_iff.mpr hx) dis
  unfold failure
  refine Eq.trans ?_ (law.trans ?_)
  swap
  · simp
  · apply expect_on_subsets
    intro B sub
    by_cases h : B.Nonempty
    · obtain ⟨x,hx⟩ := h
      have zero : 0∈B+B := mem_add.mpr ⟨x,hx,x,hx,ZModModule.add_self x⟩
      have nh : ¬∀ y∈A,¬({y}:Finset (Cube n)) ⊆ B := fun a => a x (sub hx) (singleton_subset_iff.mpr hx)
      rw [if_neg (not_not.mpr zero),if_neg nh]
    · have empty : B=∅ := not_nonempty_iff_eq_empty.mp h
      simp [empty]

theorem constant_nonzero {n : ℕ} (A : Finset (Cube n)) (p : ℝ) (z : Cube n) (nz : z≠0) :
    failure A (fun _ => p) z=(1-p^2)^((representatives A z).card/2) := by
  obtain ⟨i,hi⟩ : ∃ i,z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have zi : z i=1 := (show ∀ a:ZMod 2,a≠0 → a=1 by decide) _ hi
  have eq := edge_size A z i zi
  rw [exact_nonzero A _ z i zi,prod_const,←pow_two]
  congr 1
  omega

end Green51SparseExtraction

#print axioms Green51SparseExtraction.failure
#print axioms Green51SparseExtraction.exact_nonzero
#print axioms Green51SparseExtraction.exact_zero
#print axioms Green51SparseExtraction.constant_nonzero
