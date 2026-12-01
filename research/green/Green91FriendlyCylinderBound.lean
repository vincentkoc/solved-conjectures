import Green91ConditionalFriendlyMean

/-! # Concentration of the friendly count given a fresh query transcript -/

open Finset SimpleGraph Real Green91EdgeCutCoordinates Green91QueryTranscriptSupport
open Green91UniformGraphCube Green91ConditionalFriendlyMean Green91ResidualMarginEvent
open Green91RevealedMarginBudget Green91FairTranscriptBudget Green91AdaptiveQueryCylinder
open Green91UniformTranscriptTail Green91ResidualReadTwo
open scoped Classical

namespace Green91FriendlyCylinderBound

variable {n : ℕ}

theorem incidence_reads (hn : 2 ≤ n) (Q p U : Finset (Sym2 (Fin n))) (hU : U ⊆ edges n)
    (s : Finset (Fin n)) :
    ∃ D : Sym2 (Fin n) → Finset (Fin n), (∀ e, (D e).card = 2) ∧
      ∀ e v, v ∉ D e → ∀ A, possible Q p U s v (insert e A) ↔ possible Q p U s v A := by
  classical
  obtain ⟨fallback,_,hf⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
  let D (e : Sym2 (Fin n)) := if e ∈ edges n then e.toFinset else fallback
  refine ⟨D,fun e => ?_,fun e v hv A => ?_⟩
  · by_cases he : e ∈ edges n
    · simpa [D,he] using Sym2.card_toFinset_of_not_isDiag e
        (SimpleGraph.not_isDiag_of_mem_edgeFinset he)
    · simp [D,he,hf]
  · unfold possible
    have eq : (∑ j ∈ U, row s v j * observedBit (insert e A) j) =
        ∑ j ∈ U, row s v j * observedBit A j := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = e
      · subst j
        have he := hU hj
        have hm : v ∉ e := by simpa [D,he] using hv
        simp [row,hm]
      · simp [observedBit,h]
    rw [eq]

theorem cube_scale {E : Type*} [DecidableEq E] (U : Finset E) (a : ℝ) (f : Finset E → ℝ) :
    cube U ∅ (fun A => a*f A) = a*cube U ∅ f := by
  simp only [cube,← Finset.mul_sum]
  ring

def success (b : ℝ) (s : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) : Prop :=
  s.card = n/2 ∧ b ≤ (Green91.numFriendly (fromEdgeSet (A : Set (Sym2 (Fin n)))) s : ℝ)

theorem leaf_tail (hn : 2 ≤ n) (h : List (Sym2 (Fin n) × Bool)) (hv : valid h)
    (hq : queried h ⊆ edges n) (s : Finset (Fin n)) (t b : ℝ) (ht : 0 ≤ t) :
    cube (edges n \ queried h) (positive h) (fun A => flag (success b s A)) ≤
      exp (((exp (2*t)-1)/2)*((n:ℝ)/2+
        (2/sqrt n)*(∑ v, |score (weight Sym2.inf Sym2.sup (fun w => decide (w ∈ s)) v) h|)+
        2*(h.length:ℝ)/n)-t*b) := by
  classical
  let Q := queried h
  let p := positive h
  let U := edges n \ Q
  let P := possible Q p U s
  let F (A) := exp (t*∑ v, flag (P v A))
  obtain ⟨D,hd,reads⟩ := incidence_reads hn Q p U Finset.sdiff_subset s
  have bound := read_two_mgf D hd U P reads t
  have mean := total (show 0 < n by omega) h hv hq s
  have mult : 0 ≤ (exp (2*t)-1)/2 := by
    have ht' : 1 ≤ exp (2*t) := Real.one_le_exp_iff.2 (by positivity)
    linarith
  have point (A : Finset (Sym2 (Fin n))) (ha : A ⊆ U) :
      flag (success b s (A ∪ p)) ≤ exp (-(t*b))*F A := by
    by_cases H : success b s (A ∪ p)
    · rw [show flag (success b s (A ∪ p)) = 1 by simp [flag,H]]
      simp only [F,← Real.exp_add,Real.one_le_exp_iff]
      have hs := H.2.trans (count_domination hq (positive_subset h) ha s H.1)
      change b ≤ ∑ v, flag (P v A) at hs
      nlinarith only [mul_nonneg ht (sub_nonneg.2 hs)]
    · simp only [flag,if_neg H,F]
      positivity
  have tr : cube U p (fun A => flag (success b s A)) =
      cube U ∅ (fun A => flag (success b s (A ∪ p))) := by simp [cube]
  change cube U p _ ≤ _
  rw [tr]
  calc
    _ ≤ cube U ∅ (fun A => exp (-(t*b))*F A) := by
      apply cube_mono
      intro A ha
      simpa only [union_empty] using point A ha
    _ = _ := cube_scale U _ F
    _ ≤ exp (-(t*b))*exp (((exp (2*t)-1)/2)*∑ v, cube U ∅ (fun A => flag (P v A))) :=
      mul_le_mul_of_nonneg_left bound (exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left mean mult]

#print axioms leaf_tail
end Green91FriendlyCylinderBound
