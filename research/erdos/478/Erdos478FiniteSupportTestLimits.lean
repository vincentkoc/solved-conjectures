import Erdos478IndependentCountHistory

/-! Uniformity over all events at a finite prime-counting cutoff. -/

namespace Erdos478.JointPoisson
open Finset Filter Topology

/-- For empirical laws with common finite support, testwise limits close to a
monotone law imply a single eventual bound valid for all subsets at once.
The comparison law can have infinite support. -/
theorem finite_support_uniform {Ω X : Type*} {l : Filter X} (R : Finset Ω)
    (emp : X → Set Ω → ℝ) (ν : Set Ω → ℝ) (mono : Monotone ν)
    (supported : ∀ x E F, (∀ z∈R, (z∈E ↔ z∈F)) → emp x E=emp x F) (c : ℝ)
    (limits : ∀ E, ∃ d : ℝ, |d-ν E|≤c ∧ Tendsto (fun x ↦ emp x E) l (𝓝 d))
    {ε : ℝ} (pos : 0<ε) : ∀ᶠ x in l, ∀ E, |emp x E-ν E|<c+ε := by
  classical
  have close (E : Set Ω) : ∀ᶠ x in l, |emp x E-ν E|<c+ε := by
    obtain ⟨d,hd,lim⟩ := limits E
    filter_upwards [(Metric.tendsto_nhds.mp lim) ε pos] with x hx
    rw [Real.dist_eq] at hx
    exact (abs_sub_le _ d _).trans_lt (by linarith)
  have all : ∀ᶠ x in l, ∀ A∈R.powerset,
      |emp x (A:Set Ω)-ν A|<c+ε ∧ |emp x ((A:Set Ω)∪(R:Set Ω)ᶜ)-ν ((A:Set Ω)∪(R:Set Ω)ᶜ)|<c+ε :=
    R.powerset.eventually_all.mpr fun A _ ↦ (close A).and (close _)
  filter_upwards [all] with x hx
  intro E
  let A := R.filter (·∈E)
  have ha := hx A (mem_powerset.mpr (filter_subset _ _))
  have lower : (A:Set Ω) ⊆ E := fun z hz ↦ (mem_filter.mp hz).2
  have upper : E ⊆ (A:Set Ω) ∪ (R:Set Ω)ᶜ := by
    intro z hz
    by_cases h : z∈R
    · exact Or.inl (mem_filter.mpr ⟨h,hz⟩)
    · exact Or.inr h
  have eq1 := supported x E A (fun z hz ↦ by simp [A,hz])
  have eq2 := supported x E ((A:Set Ω)∪(R:Set Ω)ᶜ) (fun z hz ↦ by simp [A,hz])
  have lo := (abs_lt.mp ha.2).1
  have hi := (abs_lt.mp ha.1).2
  exact abs_lt.mpr ⟨by linarith [mono upper], by linarith [mono lower]⟩

#print axioms finite_support_uniform
end Erdos478.JointPoisson
