import Green91FriendlyCylinderBound
import Green91TreeLeafComparison

/-! # A finite upper bound on adaptive success in the literal Green 91 model -/

open Finset SimpleGraph Real Green91FriendlyCylinderBound Green91QueryTranscriptSupport
open Green91UniformGraphCube Green91ConditionalFriendlyMean Green91ResidualMarginEvent
open Green91RevealedMarginBudget Green91FairTranscriptBudget Green91AdaptiveQueryCylinder
open Green91UniformTranscriptTail
open scoped Classical

namespace Green91AdaptiveQueryLowerBound

abbrev Algorithm (n : ℕ) := Tree (Sym2 (Fin n)) (Finset (Fin n))

noncomputable def output {n : ℕ} (T : Algorithm n) (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (run G.edgeFinset T []).2

def succeeds {n : ℕ} (T : Algorithm n) (b : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  (output T G).card = n/2 ∧ b ≤ (Green91.numFriendly G (output T G) : ℝ)

theorem avg_add_const {E O : Type*} (T : Tree E O) (f : List (E × Bool) → O → ℝ)
    (c : ℝ) (h : List (E × Bool)) :
    avg T (fun l o => f l o + c) h = avg T f h + c := by
  induction T generalizing h with
  | leaf => rfl
  | ask e no yes hn hy =>
    simp only [avg,hn,hy]
    ring

theorem finite_bound {n : ℕ} (hn : 2 ≤ n) (T : Algorithm n) (freshT : fresh T (edges n))
    (u t B b : ℝ) (hu : 0≤u) (ht : 0≤t) :
    (Green91.prob n (succeeds T b)).toReal ≤
      (4:ℝ)^n * exp (2*(depth T:ℝ)*u^2-u*B) +
      exp (((exp (2*t)-1)/2)*((n:ℝ)/2+(2/sqrt n)*B+2*(depth T:ℝ)/n)-t*b) := by
  classical
  let bad (h : List (Sym2 (Fin n) × Bool)) := ∃ z : Fin n → Bool,
    B ≤ ∑ v, |score (weight Sym2.inf Sym2.sup z v) h|
  let K := exp (((exp (2*t)-1)/2)*((n:ℝ)/2+(2/sqrt n)*B+2*(depth T:ℝ)/n)-t*b)
  have leaf (h : List (Sym2 (Fin n) × Bool)) (s : Finset (Fin n))
      (hv : valid h) (hq : queried h ⊆ edges n) (len : h.length ≤ depth T) :
      cube (edges n \ queried h) (positive h) (fun A => flag (success b s A)) ≤ flag (bad h)+K := by
    by_cases HB : bad h
    · rw [show flag (bad h)=1 by simp [flag,HB]]
      exact (flag_le_one _ _ _).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [show flag (bad h)=0 by simp [flag,HB],zero_add]
      have hnorm : (∑ v, |score (weight Sym2.inf Sym2.sup (fun w => decide (w∈s)) v) h|) ≤ B :=
        le_of_not_ge fun hg => HB ⟨_,hg⟩
      refine (leaf_tail hn h hv hq s t b ht).trans (exp_le_exp.2 ?_)
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ (by
        have := one_le_exp_iff.2 (show 0≤2*t by positivity);linarith)
      gcongr
  have kernel := Green91TreeLeafComparison.root (edges n) T freshT
    (fun _ s A => flag (success b s A)) (fun h _ => flag (bad h)+K) leaf
  have add := avg_add_const T (fun h _ => flag (bad h)) K []
  rw [add] at kernel
  have badbound := revealed_tail (V := Fin n) T Sym2.inf Sym2.sup u B hu
  rw [Fintype.card_fin] at badbound
  rw [literal_cube]
  refine (cube_mono _ _ ?_).trans (kernel.trans (add_le_add badbound (le_refl K)))
  intro A hA
  rw [Finset.union_empty]
  have he {i : Fintype (fromEdgeSet (A : Set (Sym2 (Fin n)))).edgeSet} :
      @SimpleGraph.edgeFinset _ (fromEdgeSet (A : Set (Sym2 (Fin n)))) i = A := by
    apply Finset.coe_injective;rw [coe_edgeFinset];exact restore A hA
  let L := @run (Sym2 (Fin n)) (Finset (Fin n)) (Classical.decEq _) A T []
  have hr (i : DecidableEq (Sym2 (Fin n))) : @run _ _ i A T [] = L := by
    dsimp only [L];rw [Subsingleton.elim i (Classical.decEq _)]
  simp only [succeeds,output,he,success,flag,hr]
  split <;> exact le_rfl

#print axioms finite_bound
end Green91AdaptiveQueryLowerBound
