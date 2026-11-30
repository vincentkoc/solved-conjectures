import Green39DirectionFrequency
import Green39ExceptionalWindowPairs

/-! # Joint coverage for most pairs of directions on an independent sample -/

open Finset Real Green39GapConditioning Green39ProgressionGapEstimate Green39DirectedGapMarks
open Green39DirectionFrequency Green39ExceptionalWindowPairs Green39WeightedSubsetAverage
open Green39IndependentHitting Green39MarkedWindowLaw
open scoped Classical Pointwise

namespace Green39DirectionVacancyMoments

variable {p : ℕ} [Fact p.Prime]

def clear (m : ℕ) (d : ZMod p) (A : Finset (ZMod p)) : Prop :=
  ∀ x, ¬occurs x (window x d m) A

theorem physical {m : ℕ} {d : ZMod p} (nz : d≠0) {A : Finset (ZMod p)} (yes : A.Nonempty) :
    clear m d A ↔ A+progression d m=univ := by
  have h := fails_iff A yes nz m
  change (∀ x,¬Green39DirectedGapMarks.mark A x d m) ↔ _
  tauto

theorem identify (m : ℕ) (D : Finset (ZMod p)) (s t : ℝ) :
    vacant D m s t=avg s t univ (fun A => Green39IndependentHitting.mark (∀ d∈D,clear m d A)) := by
  apply Green39ForcedBernoulliSampling.congr_avg
  intro A _
  congr 1;apply propext
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro none d hd x hx
    exact none (d,x) (mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_univ _⟩,hx⟩)
  · intro all v hv
    obtain ⟨i,trigger⟩ := mem_filter.mp hv
    exact all v.1 (mem_product.mp i).1 v.2 trigger

noncomputable def cost (p m H L : ℕ) (s t : ℝ) : ℝ :=
  let N := (L:ℝ)*p
  let h := s*t^m
  let e := t^(m-H)
  (N*h)*(h+N*(s*e-h)+L*e+((2*L*m:ℕ):ℝ)*h)

noncomputable def law (p m : ℕ) (s t : ℝ) : ℝ := exp (-(p*(s*t^m)))

theorem marginal {m : ℕ} {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    (room : m<p) (d : ZMod p) (dn : d≠0) :
    |avg s t univ (fun A => Green39IndependentHitting.mark (clear m d A))-law p m s t|
      ≤ cost p m 0 1 s t := by
  have h := Green39ProgressionGapEstimate.bound {d} (by simpa [eq_comm] using dn) room 0
    (by simp) norm sp tp
  rw [identify] at h
  simpa [law,cost] using h

theorem joint {m H : ℕ} {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    (room : m<p) {d e : ZMod p} (dn : d≠0) (en : e≠0) (dif : d≠e)
    (ok : e∉bad d m H) :
    |avg s t univ (fun A => Green39IndependentHitting.mark (clear m d A ∧ clear m e A))-(law p m s t)^2|
      ≤ cost p m H 2 s t := by
  have h := Green39ProgressionGapEstimate.bound {d,e} (by simp [Ne.symm dn,Ne.symm en]) room H
    (pair en ok) norm sp tp
  rw [identify] at h
  have g : (law p m s t)^2=exp (-(2*(p:ℝ)*(s*t^m))) := by unfold law;rw [sq,← exp_add];congr 1;ring
  rw [g]
  simpa [dif,cost] using h

#print axioms physical
#print axioms marginal
#print axioms joint

end Green39DirectionVacancyMoments
