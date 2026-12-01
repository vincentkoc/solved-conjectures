import Erdos133CutMixing
import FormalConjectures.ErdosProblems.«133»

/-! Holding walks at each vertex fill the degree budget. The resulting
symmetric array has the same row sum at every vertex, even for irregular
graphs. The pinned diameter is the natural-valued graph diameter. -/

open Finset SimpleGraph Erdos133WalkDefectNorm Erdos133CutMixing

namespace Erdos133PaddedAdjacency

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def weight (d : ℕ) (x y : V) : ℝ :=
  mark (G.neighborFinset x) y + if x=y then (d:ℝ)+1-G.degree x else 0

theorem symmetric (d : ℕ) (x y : V) : weight G d x y=weight G d y x := by
  by_cases h:x=y
  · subst y
    rfl
  · simp [weight,mark,h,Ne.symm h,G.adj_comm y x]

theorem row_sum (d : ℕ) (x : V) : ∑ y,weight G d x y=(d:ℝ)+1 := by
  simp only [weight,sum_add_distrib,mark_mass,G.card_neighborFinset_eq_degree,
    sum_ite_eq,mem_univ,if_true]
  ring

theorem nonneg_weight (d : ℕ) (bound : ∀ x,G.degree x ≤ d) (x y : V) :
    0 ≤ weight G d x y := by
  have hx : (G.degree x:ℝ)≤d := by exact_mod_cast bound x
  by_cases eq:x=y <;> by_cases adj:G.Adj x y <;> simp [weight,mark,eq,adj] <;> linarith

theorem positive_step (d : ℕ) (bound : ∀ x,G.degree x ≤ d) {x y : V}
    (step : x=y ∨ G.Adj x y) : 1 ≤ weight G d x y := by
  have hx : (G.degree x:ℝ)≤d := by exact_mod_cast bound x
  rcases step with rfl|adj
  · simp [weight,mark]
    linarith
  · simp [weight,mark,adj,adj.ne]

theorem zero_weight (d : ℕ) {x y : V} (hne : x≠y) (notadj : ¬G.Adj x y) :
    weight G d x y=0 := by simp [weight,mark,hne,notadj]

theorem two_steps (diam : G.diam=2) (x y : V) :
    ∃ z,(x=z ∨ G.Adj x z) ∧ (z=y ∨ G.Adj z y) := by
  by_cases eq : x=y
  · exact ⟨x,Or.inl rfl,Or.inl eq⟩
  by_cases a : G.Adj x y
  · exact ⟨x,Or.inl rfl,Or.inr a⟩
  have hd : G.ediam=2 := by
    simpa only [SimpleGraph.diam,ENat.toNat_eq_iff (by decide : (2:ℕ)≠0),Nat.cast_ofNat] using diam
  have le : G.edist x y≤2 := G.edist_le_ediam.trans hd.le
  by_contra h
  have ne : (G.commonNeighbors x y)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨xz,yz⟩ := G.mem_commonNeighbors.mp hz
    exact h ⟨z,Or.inr xz,Or.inr yz.symm⟩
  exact (not_lt_of_ge le) (G.two_lt_edist_iff.mpr ⟨eq,a,ne⟩)

theorem covers (d : ℕ) (bound : ∀ x,G.degree x ≤ d) (diam : G.diam=2) (x y : V) :
    1 ≤ square (weight G d) x y := by
  obtain ⟨z,xz,zy⟩ := two_steps G diam x y
  calc
    (1:ℝ)=1*1 := by norm_num
    _ ≤ weight G d x z*weight G d z y := by
      apply mul_le_mul (positive_step G d bound xz) (positive_step G d bound zy) zero_le_one
      exact nonneg_weight G d bound _ _
    _ ≤ _ := single_le_sum (fun j _ => mul_nonneg (nonneg_weight G d bound x j)
      (nonneg_weight G d bound j y)) (mem_univ z)

end Erdos133PaddedAdjacency
