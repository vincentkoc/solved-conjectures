import SubprimeTwoRunBoxes
import SubprimeTwoRunMonotone

/-! A monotone six-parameter sign certificate needs only the four dyadic corners. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def blend (X : Axis → ℚ) (f : Axis → Fraction) (i : Axis) : ℚ :=
  match i with
  | .t | .s => X i
  | _ => (f i).value

def runCorners (z : ℤ) (B : Box) (f : Axis → Fraction) : Bool :=
  corners z (lower B) (upper B) [.t,.s] f

theorem blend_sign (z : ℤ) (B : Box) (j : Axis → ℕ) (X : Axis → ℚ) (f : Axis → Fraction)
    (hb : ValidBox B) (hw : Within j B) (hf : Fits j X) (hden : ∀ i, (f i).den ≠ 0)
    (hs : runCorners z B f = true) : 0 < (z:ℚ) * chi (blend X f) := by
  apply corners_sound z (lower B) (upper B) (fun i => (endpoint_den i _).1)
    (fun i => (endpoint_den i _).2) [.t,.s] f (blend X f) hden _ _ hs
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> exact enclosing B j X hb hw hf _
  · intro i hi
    cases i <;> simp_all [blend]

theorem run_bounds (i : Axis) (hi : i=.t ∨ i=.s) (j : Axis → ℕ) (X : Axis → ℚ)
    (hj : ∀ k, j k < (grid k).size) (hf : Fits j X) : -1/2 ≤ X i ∧ X i ≤ 1/4 := by
  rcases hi with rfl | rfl
  all_goals
    let B : Box := fun k => ⟨0,(grid k).size-1⟩
    have hB : ValidBox B := by intro k; cases k <;> decide
    have hw : Within j B := fun k => ⟨Nat.zero_le _,Nat.le_pred_of_lt (hj k)⟩
    exact enclosing B j X hB hw hf _

theorem divisor_lower_nonneg (B : Box) (i : Axis) (ht : i ≠ .t) (hs : i ≠ .s) :
    0 ≤ (lower B i).value := by
  have h : ∀ j : Fin divisorAtoms.size, 0 ≤ divisorAtoms[j].lo.value := by decide +kernel
  have hg : grid i = divisorAtoms := by cases i <;> simp_all [grid]
  simp only [lower,atomAt]
  split
  next hj =>
    rw [hg] at hj
    simpa [hg] using h ⟨_,hj⟩
  next => decide +kernel

theorem four_corner_exclusion (B : Box) (j : Axis → ℕ) (X : Axis → ℚ) (hb : ValidBox B)
    (hw : Within j B) (hf : Fits j X)
    (hs : runCorners 1 B (upper B) = true ∨ runCorners (-1) B (lower B) = true) : chi X ≠ 0 := by
  have hj (i : Axis) := (hw i).2.trans_lt (hb i)
  have ht := run_bounds .t (Or.inl rfl) j X hj hf
  have hs' := run_bounds .s (Or.inr rfl) j X hj hf
  have he (i : Axis) := enclosing B j X hb hw hf i
  have hpos (i : Axis) (ht : i ≠ .t) (hs : i ≠ .s) : 0 ≤ (lower B i).value :=
    divisor_lower_nonneg B i ht hs
  rcases hs with h | h
  · have hh := blend_sign 1 B j X (upper B) hb hw hf (fun i => (endpoint_den _ _).2) h
    have hm : chi (blend X (upper B)) ≤ chi X := node_antitone ht hs'
      ((hpos .p (by decide) (by decide)).trans (he .p).1) ((hpos .q (by decide) (by decide)).trans (he .q).1)
      ((hpos .u (by decide) (by decide)).trans (he .u).1) ((hpos .v (by decide) (by decide)).trans (he .v).1)
      (he .p).2 (he .q).2 (he .u).2 (he .v).2
    norm_num at hh
    exact (hh.trans_le hm).ne'
  · have hh := blend_sign (-1) B j X (lower B) hb hw hf (fun i => (endpoint_den _ _).1) h
    have hm : chi X ≤ chi (blend X (lower B)) := node_antitone ht hs'
      (hpos .p (by decide) (by decide)) (hpos .q (by decide) (by decide))
      (hpos .u (by decide) (by decide)) (hpos .v (by decide) (by decide))
      (he .p).1 (he .q).1 (he .u).1 (he .v).1
    norm_num at hh
    exact (hm.trans_lt hh).ne

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.four_corner_exclusion
