import Green53DualParityTuples
import Green53WalshFrameRows

/-! # Short subset relations in a labelled family and in its distinct rows -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts
open scoped Classical
variable {P J:Type*} [Fintype P] [Fintype J]

def relationFree (r:P→V J) (d:ℕ) := ∀ T:Finset P,T.Nonempty→T.card≤d→∑ i∈T,r i≠0

theorem short_of_subsets (r:P→V J) {d:ℕ} (h:relationFree r d) : ShortIndependent r d := by
  classical
  intro c card zero
  let T := univ.filter (fun p=>c p≠0)
  have mask : (∑ p,c p • r p)=∑ p∈T,r p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    rcases (show ∀ x:F,x=0 ∨ x=1 by decide) (c p) with z|o
    · simp [z]
    · simp [o]
  funext p
  by_contra bad
  have nz : c p≠0 := bad
  exact h T ⟨p,mem_filter.mpr ⟨mem_univ _,nz⟩⟩ card (mask.symm.trans zero)

theorem injective_of_two (r:P→V J) (h:relationFree r 2) : Function.Injective r := by
  classical
  intro p q eq
  by_contra ne
  apply h {p,q} (by simp) (by simp [ne])
  rw [sum_pair ne,eq,ZModModule.add_self]

theorem image_independent (r:P→V J) (A:Finset (V J)) (d:ℕ)
    (hit:∀ x:A,∃ i,r i=x.val) (h:relationFree r d) : ShortIndependent (fun x:A=>x.val) d := by
  classical
  let pick (x:A) := (hit x).choose
  have atPick (x:A) : r (pick x)=x.val := (hit x).choose_spec
  let e : A ↪ P := ⟨pick,fun x y eq=>Subtype.ext ((atPick x).symm.trans ((congrArg r eq).trans (atPick y)))⟩
  apply short_of_subsets
  intro T live size zero
  apply h (T.map e) live.map (by simpa using size)
  rw [sum_map]
  change ∑ x∈T,r (pick x)=0
  simpa only [atPick] using zero

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.relationFree
#print axioms Green53DualDistancePairs.short_of_subsets
#print axioms Green53DualDistancePairs.injective_of_two
#print axioms Green53DualDistancePairs.image_independent
