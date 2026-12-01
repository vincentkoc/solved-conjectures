import Green91ResidualStarScores
import Green91QueryTranscriptSupport

/-! # Dominate the literal friendly-vertex event after an adaptive transcript -/

open Finset SimpleGraph Green91CentredBisectionMargins Green91EdgeCutCoordinates
open Green91UniformGraphCube Green91QueryTranscriptSupport Green91FairTranscriptBudget
open Green91RevealedMarginBudget Green91ResidualStarScores Green91UniformTranscriptTail
open scoped Classical

namespace Green91ResidualMarginEvent

variable {n : ℕ}

def exposed (Q p : Finset (Sym2 (Fin n))) (s : Finset (Fin n)) (v : Fin n) : ℤ :=
  ∑ e ∈ Q, row s v e * observedBit p e

def possible (Q p U : Finset (Sym2 (Fin n))) (s : Finset (Fin n))
    (v : Fin n) (A : Finset (Sym2 (Fin n))) : Prop :=
  0 < ((exposed Q p s v).natAbs : ℤ) + ∑ e ∈ U, row s v e * observedBit A e

theorem transcript_score (h : List (Sym2 (Fin n) × Bool)) (hv : valid h)
    (hq : queried h ⊆ edges n) (s : Finset (Fin n)) (v : Fin n) :
    (exposed (queried h) (positive h) s v : ℝ) =
      score (weight Sym2.inf Sym2.sup (fun w => decide (w ∈ s)) v) h := by
  unfold exposed
  rw [score_set h hv,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Int.cast_mul,weight_cast s v (hq he)]
  by_cases hp : e ∈ positive h <;> simp [observedBit,hp]

theorem actual_implies {Q p A : Finset (Sym2 (Fin n))} (hq : Q ⊆ edges n) (hp : p ⊆ Q)
    (ha : A ⊆ edges n \ Q) (s : Finset (Fin n)) (hs : s.card = n/2) (v : Fin n)
    (h : 0 < Green91.friendliness (fromEdgeSet ((A ∪ p : Finset _) : Set _)) s v) :
    possible Q p (edges n \ Q) s v A := by
  classical
  let G : SimpleGraph (Fin n) := fromEdgeSet ((A ∪ p : Finset _) : Set _)
  have hG {i : Fintype G.edgeSet} : @SimpleGraph.edgeFinset _ G i = A ∪ p := by
    apply Finset.coe_injective
    rw [coe_edgeFinset]
    exact restore _ (Finset.union_subset (ha.trans Finset.sdiff_subset) (hp.trans hq))
  have e := margin_sum G s v
  have res : (∑ e ∈ edges n \ Q, row s v e * observedBit (A ∪ p) e) =
      ∑ e ∈ edges n \ Q, row s v e * observedBit A e := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn : j ∉ p := Finset.notMem_mono hp (mem_sdiff.1 hj).2
    simp [observedBit,hn]
  have rev : (∑ e ∈ Q, row s v e * observedBit (A ∪ p) e) = exposed Q p s v := by
    unfold exposed
    apply Finset.sum_congr rfl
    intro j hj
    have hn : j ∉ A := fun hA => (mem_sdiff.1 (ha hA)).2 hj
    simp [observedBit,hn]
  rw [hG,←Finset.sum_sdiff hq,res,rev] at e
  have o := bisection_offset s hs v
  have hm : exposed Q p s v ≤ ((exposed Q p s v).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]; exact le_abs_self _
  change 0 < Green91.friendliness G s v at h
  unfold possible
  omega

theorem count_domination {Q p A : Finset (Sym2 (Fin n))} (hq : Q ⊆ edges n) (hp : p ⊆ Q)
    (ha : A ⊆ edges n \ Q) (s : Finset (Fin n)) (hs : s.card = n/2) :
    ((Green91.numFriendly (fromEdgeSet ((A ∪ p : Finset _) : Set _)) s : ℕ) : ℝ) ≤
      ∑ v, flag (possible Q p (edges n \ Q) s v A) := by
  classical
  simp only [Green91.numFriendly,flag,Finset.sum_boole]
  gcongr
  intro h
  exact actual_implies hq hp ha s hs _ h

#print axioms count_domination
#print axioms transcript_score
end Green91ResidualMarginEvent
