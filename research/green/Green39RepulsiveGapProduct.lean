import Green39ProgressionWindowGeometry
import Green39GapConditioning

/-! # Product upper bound for avoiding a family of repulsive marked windows -/

open Finset Real Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39GapConditioning
open Green39DirectedGapMarks Green39ProgressionWindowGeometry
open scoped Classical

namespace Green39RepulsiveGapProduct

variable {X : Type*} [Fintype X] [DecidableEq X]

def clearOn (B : X → Finset X) (S A : Finset X) : Prop := ∀ a∈S, ¬occurs a (B a) A

theorem product_bound {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    (B : X → Finset X) (away : ∀ a,a∉B a)
    (repel : ∀ a b, b≠a → ∀ A, occurs b (B b) (force a (B a) A) → occurs b (B b) A)
    (S : Finset X) :
    avg s t univ (fun A => Green39IndependentHitting.mark (clearOn B S A)) ≤
      ∏ a∈S,(1-s*t^(B a).card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [clearOn,Green39IndependentHitting.mark,constant norm]
  | @insert a S fresh ih =>
    let E := fun A => clearOn B S A
    let f := fun A => Green39IndependentHitting.mark (E A)
    let g := fun A => Green39IndependentHitting.mark (clearOn B (insert a S) A)
    let h := fun A => if occurs a (B a) A then f A else 0
    have ht (A : Finset X) : 1*g A+1*h A=f A := by
      have eq : clearOn B (insert a S) A ↔ ¬occurs a (B a) A ∧ E A := by simp [clearOn,E]
      by_cases hit : occurs a (B a) A <;> by_cases old : E A <;>
        simp [g,h,f,Green39IndependentHitting.mark,eq,hit,old]
    have parts := (linear s t 1 1 (univ : Finset X) g h).symm.trans (congr_avg s t univ (fun A _ => ht A))
    simp only [one_mul] at parts
    have rising : avg s t univ f ≤ avg s t univ (fun A => f (force a (B a) A)) := by
      apply avg_mono sp tp
      intro A _
      by_cases e : E A
      · have ef : E (force a (B a) A) := fun b hb obs => e b hb
          (repel a b (fun eq => fresh (eq ▸ hb)) A obs)
        simp [f,Green39IndependentHitting.mark,e,ef]
      · simpa [f,Green39IndependentHitting.mark,e] using
          Green39IndependentHitting.nonneg_mark (E (force a (B a) A))
    have hit := law norm a (B a) (away a) f
    change avg s t univ h=_ at hit
    have non : 0 ≤ s*t^(B a).card := by positivity
    have step := (mul_le_mul_of_nonneg_left rising non).trans_eq hit.symm
    have t1 : t≤1 := by linarith
    have s1 : s≤1 := by linarith
    have prob : s*t^(B a).card≤1 := (mul_le_mul_of_nonneg_left
      (pow_le_one₀ tp t1) sp).trans (by simpa using s1)
    rw [prod_insert fresh]
    change avg s t univ g≤_
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr prob))
    change avg s t univ g≤(1-s*t^(B a).card)*avg s t univ f
    linarith only [parts,step]

theorem forward {p : ℕ} [Fact p.Prime] (m : ℕ) (d : ZMod p) (a b : ZMod p) (diff : b≠a)
    (A : Finset (ZMod p)) (after : occurs b (window b d m) (force a (window a d m) A)) :
    occurs b (window b d m) A := by
  by_cases cross : a∈window b d m ∨ b∈window a d m
  · exact (incompatible diff cross A after).elim
  · have no := not_or.mp cross
    have dis : Disjoint (window b d m) (window a d m) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      apply not_nonempty_iff_eq_empty.mp
      intro meet
      exact cross (nested diff meet)
    simpa only [Finset.sdiff_eq_self_of_disjoint dis] using (compatible diff no.1 no.2 A).mp after

#print axioms product_bound
#print axioms forward

end Green39RepulsiveGapProduct
