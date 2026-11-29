import Green53ColumnTwinIndices
import Green53SyndromeHammingBalance

/-! # Signed readings on two identical halves of the coordinate set -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {J C : Type*} [Fintype J] [Fintype C]

noncomputable def rowScore {L : Type*} [Fintype L] (c x : L → F) : ℝ :=
  ∑ j, spin (c j)*spin (x j)

def twinWord {s : C → ℕ} (e : splitIndex s ≃ J) (r : remainderIndex s → F)
    (uv : (halfIndex s → F) × (halfIndex s → F)) : J → F :=
  fun j => Sum.elim uv.1 (Sum.elim (fun k => uv.2 k+1) r) (e.symm j)

theorem twin_injective {s : C → ℕ} (e : splitIndex s ≃ J) (r : remainderIndex s → F) :
    Function.Injective (twinWord e r) := by
  intro u v eq
  apply Prod.ext
  · funext k
    simpa [twinWord] using congrFun eq (e (.inl k))
  · funext k
    have h := congrFun eq (e (.inr (.inl k)))
    simpa [twinWord] using h

theorem twin_score {m : ℕ} (c : Fin m → J → F) {s : (Fin m → F) → ℕ}
    (e : splitIndex s ≃ J)
    (first : ∀ a : halfIndex s, Green53AlignedBallPatterns.column c (e (.inl a))=a.1 ∧
      Green53AlignedBallPatterns.column c (e (.inr (.inl a)))=a.1)
    (last : ∀ a : remainderIndex s, Green53AlignedBallPatterns.column c (e (.inr (.inr a)))=a.1)
    (r : remainderIndex s → F) (u v : halfIndex s → F) (i : Fin m) :
    rowScore (c i) (twinWord e r (u,v)) =
      rowScore (fun a : halfIndex s => a.1 i) u - rowScore (fun a : halfIndex s => a.1 i) v +
      rowScore (fun a : remainderIndex s => a.1 i) r := by
  classical
  let g (j : J) := spin (c i j)*spin (twinWord e r (u,v) j)
  have left (a : halfIndex s) : g (e (.inl a))=spin (a.1 i)*spin (u a) := by
    have h : c i (e (.inl a))=a.1 i := congrFun (first a).1 i
    simp [g,twinWord,h]
  have right (a : halfIndex s) : g (e (.inr (.inl a)))= -(spin (a.1 i)*spin (v a)) := by
    have h : c i (e (.inr (.inl a)))=a.1 i := congrFun (first a).2 i
    simp [g,twinWord,h,spin_add]
  have rest (a : remainderIndex s) : g (e (.inr (.inr a)))=spin (a.1 i)*spin (r a) := by
    have h : c i (e (.inr (.inr a)))=a.1 i := congrFun (last a) i
    simp [g,twinWord,h]
  change ∑ j, g j = _
  rw [←e.sum_comp g]
  simp only [splitIndex, Fintype.sum_sum_type, left, right, rest, sum_neg_distrib, rowScore]
  ring
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.rowScore
#print axioms Green53AlignedGaussianWindows.twinWord
#print axioms Green53AlignedGaussianWindows.twin_injective
#print axioms Green53AlignedGaussianWindows.twin_score
