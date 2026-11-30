import Green39ForcedBernoulliSampling
import Green39IndependentHitting

/-! # Independent sampling inside a window with forbidden positions -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open scoped Classical

namespace Green39SparseWindowMass

variable {X : Type*} [DecidableEq X]

theorem marginal {s t : ℝ} (st : s+t=1) (W S : Finset X) (sub : W ⊆ S)
    (f : Finset X → ℝ) : avg s t S (fun A => f (A ∩ W)) = avg s t W f := by
  have part : W ∪ (S \ W) = S := by ext x;simp;tauto
  have away : Disjoint W (S \ W) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  conv_lhs => rw [←part,split s t W (S \ W) away]
  apply congr_avg
  intro U su
  refine (congr_avg s t (S \ W) (g:=fun _ => f U) ?_).trans (constant st _ _)
  intro V sv
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact (mem_union.mp a).resolve_right fun v => (mem_sdiff.mp (sv v)).2 b
  · intro h
    exact mem_inter.mpr ⟨mem_union_left _ h,su h⟩

def sparse (F : Finset X) (r : ℕ) (A : Finset X) : Prop := A ⊆ F ∧ A.card ≤ r

omit [DecidableEq X] in
theorem lower {s t : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t) (W F : Finset X) (free : F ⊆ W) (r : ℕ) :
    ((F.card.choose r:ℕ):ℝ)*s^r*t^(W.card-r) ≤ avg s t W (fun A => mark (sparse F r A)) := by
  classical
  have sub : F.powersetCard r ⊆ W.powerset := fun A ha => mem_powerset.mpr ((mem_powersetCard.mp ha).1.trans free)
  calc
    _ = ∑ _A ∈ F.powersetCard r, s^r*t^(W.card-r) := by simp;ring
    _ = ∑ A ∈ F.powersetCard r, s^A.card*t^(W.card-A.card)*mark (sparse F r A) := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨inc,num⟩ := mem_powersetCard.mp ha
      have yes : sparse F r A := ⟨inc,num.le⟩
      simp [num,mark,yes]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun A _ _ => mul_nonneg (by positivity) (nonneg_mark _)

theorem absent {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) (S W F : Finset X)
    (sub : W ⊆ S) (free : F ⊆ W) (r : ℕ) :
    avg s t S (fun A => mark (¬sparse F r (A∩W))) ≤ 1-((F.card.choose r:ℕ):ℝ)*s^r*t^(W.card-r) := by
  rw [marginal norm W S sub (fun U => mark (¬sparse F r U))]
  have pair : avg s t W (fun A => mark (¬sparse F r A))+avg s t W (fun A => mark (sparse F r A))=1 := by
    rw [←constant norm W (1:ℝ)]
    unfold avg
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : sparse F r A <;> simp [mark,h]
  linarith only [pair,lower sp tp W F free r]

#print axioms marginal
#print axioms lower
#print axioms absent

end Green39SparseWindowMass
