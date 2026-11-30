import Green39AdaptiveProgressionThreshold

/-! # One fixed-size comparison for an entire catalogue of progressions -/

open Finset Real Filter Topology Green39WeightedSubsetAverage Green39IndependentHitting
open Green39DirectedGapMarks Green39ExceptionalWindowPairs Green39IndependentSliceProbability
open Green39PrimeDirectionTails Green39PrimeAffineThreshold Green39PrimeGapIntensity Green39GapWindowScale
open scoped Classical Pointwise

namespace Green39PrescribedDirectionUnion

theorem union_bound {I X : Type*} [Fintype X] (D : Finset I) (P : I → Finset X → Prop)
    {s t : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t) :
    avg s t univ (fun A => Green39IndependentHitting.mark (∃ i∈D,P i A)) ≤
      ∑ i∈D, avg s t univ (fun A => Green39IndependentHitting.mark (P i A)) := by
  have bound := avg_mono sp tp (univ : Finset X)
    (f:=fun A => Green39IndependentHitting.mark (∃ i∈D,P i A))
    (g:=fun A => ∑ i∈D, Green39IndependentHitting.mark (P i A)) (by
      intro A _
      by_cases win : ∃ i∈D,P i A
      · obtain ⟨i,hi,yes⟩ := win
        have h := single_le_sum (fun j (_ : j∈D) => nonneg_mark (P j A)) hi
        simpa [Green39IndependentHitting.mark,yes,show ∃ j∈D,P j A from ⟨i,hi,yes⟩] using h
      · rw [Green39IndependentHitting.mark,if_neg win]
        exact sum_nonneg (fun j _ => nonneg_mark (P j A)))
  apply bound.trans_eq
  unfold avg;simp_rw [mul_sum];rw [sum_comm]

def succeeds {p : ℕ} [NeZero p] (D : Finset (ZMod p)) (m : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ d∈D,A+progression d m=univ

noncomputable def probability (p : Prime) (c : ℝ) (D : Finset (ZMod p.val)) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (succeeds D (width 1 c p)) (K p)

theorem finite {p k m : ℕ} [Fact p.Prime] (root : p.sqrt=k) (two : 2≤Green39DirectionScale.cutoff k)
    (D : Finset (ZMod p)) (nz : ∀ d∈D,d≠0) (room : m<p) :
    chance (succeeds D m) k ≤ D.card*exp (-(p*(density 1 k*(1-density 1 k)^m)))+
      16/(Green39DirectionScale.cutoff k:ℝ)^6 := by
  have inc {A B : Finset (ZMod p)} (sub : A⊆B) : succeeds D m A → succeeds D m B := by
    rintro ⟨d,hd,full⟩
    exact ⟨d,hd,eq_univ_of_forall (fun x =>
      (add_subset_add sub (Subset.rfl : progression d m⊆progression d m)) (full ▸ mem_univ x))⟩
  obtain ⟨sp,tp,upper⟩ := Green39ExactDirectionTail.upper_sample root two (succeeds D m) (fun _ _ sub => inc sub)
  apply upper.trans
  apply add_le_add _ le_rfl
  apply (union_bound D (fun d A => A+progression d m=univ) sp tp).trans
  have norm : density 1 k+(1-density 1 k)=1 := by ring
  have h := sum_le_sum (s:=D) (fun d hd => Green39AllDirectionsVacancy.one_direction norm sp tp room d (nz d hd))
  simpa only [sum_const,nsmul_eq_mul] using h

theorem prime (c : ℝ) : ∀ᶠ p : Prime in atTop,∀ (D : Finset (ZMod p.val)), (∀ d∈D,d≠0) →
    probability p c D ≤ D.card*centre 1 c 1 p+16/(J p:ℝ)^6 := by
  filter_upwards [admissible (γ:=1) le_rfl c 1] with p ⟨two,_,room,_⟩ D nz
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact finite rfl two D nz room

#print axioms union_bound
#print axioms finite
#print axioms prime

end Green39PrescribedDirectionUnion
