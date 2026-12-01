import SubprimeTwoRunInterpolation
import SubprimeTwoRunNumerator

/-! A finite integer corner test excluding roots on rational rectangles. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def signedAt (z : ℤ) (f : Axis → Fraction) : Bool :=
  decide (0 < z * numerator (f .t) (f .s) (f .p) (f .q) (f .u) (f .v))

theorem signedAt_sound (z : ℤ) (f : Axis → Fraction) (hf : ∀ i, (f i).den ≠ 0)
    (h : signedAt z f = true) : 0 < (z:ℚ) * chi (fun i => (f i).value) := by
  have hz : (0:ℤ) < z * numerator (f .t) (f .s) (f .p) (f .q) (f .u) (f .v) :=
    of_decide_eq_true h
  have hn := numerator_spec (f .t) (f .s) (f .p) (f .q) (f .u) (f .v)
    (hf _) (hf _) (hf _) (hf _) (hf _) (hf _)
  have hd (a b c : Axis) : (0:ℚ) < (scaleZ (f a) (f b) (f c):ℤ) := by
    dsimp [scaleZ]; push_cast
    have pos (i : Axis) : (0:ℚ) < (f i).den := by exact_mod_cast Nat.pos_of_ne_zero (hf i)
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pos a)) (pos c)) (pos b)
  have hq : (0:ℚ) < (z:ℚ) * (numerator (f .t) (f .s) (f .p) (f .q) (f .u) (f .v):ℤ) := by
    exact_mod_cast hz
  rw [hn] at hq
  push_cast at hq
  change 0 < (z:ℚ) * characteristic _ _ _ _ _ _
  have hd' := mul_pos (hd .s .u .v) (hd .t .p .q)
  exact pos_of_mul_pos_right (by convert hq using 1; ring : 0 < ((scaleZ (f .s) (f .u) (f .v):ℚ) *
    (scaleZ (f .t) (f .p) (f .q):ℚ)) * ((z:ℚ) * characteristic _ _ _ _ _ _)) hd'.le

def corners (z : ℤ) (l u : Axis → Fraction) : List Axis → (Axis → Fraction) → Bool
  | [], f => signedAt z f
  | i::is, f =>
    corners z l u is (Function.update f i (l i)) &&
      (decide (l i = u i) || corners z l u is (Function.update f i (u i)))

theorem corners_sound (z : ℤ) (l u : Axis → Fraction)
    (hl : ∀ i, (l i).den ≠ 0) (hu : ∀ i, (u i).den ≠ 0)
    (is : List Axis) (f : Axis → Fraction) (X : Axis → ℚ) (hf : ∀ i, (f i).den ≠ 0)
    (hb : ∀ i ∈ is, (l i).value ≤ X i ∧ X i ≤ (u i).value)
    (hm : ∀ i ∉ is, X i = (f i).value) (ok : corners z l u is f = true) :
    0 < (z:ℚ) * chi X := by
  induction is generalizing X f with
  | nil =>
    have he : X = fun i => (f i).value := funext (fun i => hm i (by simp))
    rw [he]; exact signedAt_sound z f hf ok
  | cons i is ih =>
    obtain ⟨ha,hb'⟩ := hb i (by simp)
    simp only [corners, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨okl, oku⟩ := ok
    have endpoint (a : Fraction) (had : a.den ≠ 0) (hlo : (l i).value ≤ a.value)
        (hup : a.value ≤ (u i).value) (hh : corners z l u is (Function.update f i a) = true) :
        0 < (z:ℚ) * chi (Function.update X i a.value) := by
      apply ih (Function.update f i a) (Function.update X i a.value) _ _ _ hh
      · intro j; by_cases hji : j=i <;> simp [Function.update,hji,had,hf]
      · intro j hj
        by_cases hji : j=i
        · subst j; simpa using And.intro hlo hup
        · simpa [Function.update,hji] using hb j (List.mem_cons_of_mem _ hj)
      · intro j hj
        by_cases hji : j=i
        · subst j; simp
        · simp [Function.update,hji,hm j (by simp [hji,hj])]
    apply signed_between X i _ _ _ ha hb'
    · exact endpoint _ (hl i) le_rfl (ha.trans hb') okl
    · apply endpoint _ (hu i) (ha.trans hb') le_rfl
      rcases oku with he | h
      · rw [← he]; exact okl
      · exact h

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.corners_sound
