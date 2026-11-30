import Green39SparseWindowMass
import Green39RegularReadFamilies

/-! # Disjoint tests for sparse centre windows in a Bernoulli sample -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open Green39SparseWindowMass
open scoped Classical

namespace Green39DisjointWindowProbability

theorem upper {X J : Type*} [DecidableEq X] [Fintype J] [DecidableEq J] (S : Finset X)
    (W F : J → Finset X) (apart : Pairwise fun i j => Disjoint (W i) (W j))
    (inside : ∀ j, W j ⊆ S) (free : ∀ j, F j ⊆ W j) {s t : ℝ}
    (sp : 0 < s) (tp : 0 < t) (norm : s+t=1) (r : ℕ) (η : ℝ)
    (mass : ∀ j, η ≤ (((F j).card.choose r:ℕ):ℝ)*s^r*t^((W j).card-r)) :
    avg s t S (fun A => mark (∀ j, ¬sparse (F j) r (A∩W j))) ≤ (1-η)^(Fintype.card J) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl empty =>
    simp [mark,constant norm]
  | inr inhabited =>
    let owner := fun x : X => if hx : ∃ j, x ∈ W j then Classical.choose hx else Classical.choice inhabited
    have owns (j) (x) (mem : x ∈ W j) : owner x=j := by
      have found : ∃ j, x ∈ W j := ⟨j,mem⟩
      dsimp [owner]
      rw [dif_pos found]
      by_contra ne
      exact disjoint_left.mp (apart ne) (Classical.choose_spec found) mem
    let D : X → Finset J := fun x => {owner x}
    let g := fun j (A : Finset X) => mark (¬sparse (F j) r (A∩W j))
    have reads (x j) (miss : j ∉ D x) (A : Finset X) : g j (insert x A)=g j A := by
      have outside : x ∉ W j := fun h => miss (mem_singleton.mpr (owns j x h).symm)
      dsimp [g]
      rw [insert_inter_of_notMem outside]
    have f := Green39RegularReadFamilies.product_bound D sp tp norm (w:=1) (by norm_num)
      (fun x => by simp [D]) S g (fun j A => nonneg_mark _) reads
    simp only [Real.rpow_one] at f
    have id (A : Finset X) : mark (∀ j, ¬sparse (F j) r (A∩W j))=∏ j,g j A := by
      by_cases yes : ∀ j, ¬sparse (F j) r (A∩W j)
      · simp [mark,g,yes]
      · obtain ⟨j,h⟩ := not_forall.mp yes
        rw [mark,if_neg yes]
        symm
        exact prod_eq_zero (mem_univ j) (by simp [g,mark,h])
    simp_rw [id]
    refine f.trans ?_
    have nn (j) : 0 ≤ avg s t S (g j) := by
      unfold avg
      exact sum_nonneg fun A _ => mul_nonneg (by positivity) (nonneg_mark _)
    simpa using (prod_le_prod (s:=univ) (f:=fun j => avg s t S (g j)) (g:=fun _ => 1-η)
      (fun j _ => nn j) fun j _ => (absent norm sp.le tp.le S (W j) (F j) (inside j) (free j) r).trans
        (sub_le_sub_left (mass j) 1))

#print axioms upper

end Green39DisjointWindowProbability
