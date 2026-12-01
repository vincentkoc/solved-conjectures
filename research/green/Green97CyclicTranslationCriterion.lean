import Green97CyclicFibreChart
import Green97QueenFibreParameters

/-! A translation by one row step determines every shift in its cyclic subgroup. -/

namespace Green97CyclicTranslationCriterion

open Green97TranslationFibres Green97CyclicFibreChart

variable (d m : ℕ) [NeZero d] [NeZero m]

def GoodSlope (k : ZMod m) : Prop := IsUnit k ∧ IsUnit (k - 1) ∧ IsUnit (k + 1)

theorem injective_mul (k : ZMod m) : Function.Injective (k * ·) ↔ IsUnit k := by
  constructor
  · intro h
    exact isUnit_iff_exists_inv.mpr ((Finite.surjective_of_injective h) 1)
  · intro h _ _ he
    exact h.mul_right_inj.mp he

theorem slope_board (k : ZMod m) : Board (AddMonoidHom.mulLeft k) ↔ GoodSlope m k := by
  have hs : (fun x : ZMod m ↦ k * x - x) = ((k - 1) * ·) := by
    funext x; ring
  have hp : (fun x : ZMod m ↦ k * x + x) = ((k + 1) * ·) := by
    funext x; ring
  change Function.Injective (k * ·) ∧ Function.Injective (fun x ↦ k * x - x) ∧
    Function.Injective (fun x ↦ k * x + x) ↔ _
  rw [hs, hp, injective_mul, injective_mul, injective_mul]
  rfl

def Shift (f : ZMod (d * m) → ZMod (d * m)) (k : ZMod m) : Prop :=
  ∀ x, f (x + (d : ZMod (d * m))) = f x + embed d m k

omit [NeZero d] [NeZero m] in
theorem embed_one : embed d m 1 = (d : ZMod (d * m)) := by
  simpa only [Nat.cast_one, mul_one] using embed_nat d m 1

theorem shift_iff (f : ZMod (d * m) → ZMod (d * m)) (k : ZMod m) :
    Shift d m f k ↔ (chart d m).Respects (AddMonoidHom.mulLeft k) f := by
  constructor
  · intro h x t
    change f (x + embed d m t) = f x + embed d m (k * t)
    have loop (u : ℕ) : f (x + embed d m (u : ZMod m)) = f x + embed d m (k * (u : ZMod m)) := by
      induction u with
      | zero => simp
      | succ u ih =>
        simp only [Nat.cast_succ, mul_add, mul_one, map_add, ← add_assoc, embed_one]
        rw [h _, ih]
    simpa only [ZMod.natCast_zmod_val] using loop t.val
  · intro h x
    simpa only [chart, embed_one, AddMonoidHom.coe_mulLeft, mul_one] using h x 1

theorem unique_slope (f : ZMod (d * m) → ZMod (d * m)) {j k : ZMod m}
    (hj : Shift d m f j) (hk : Shift d m f k) : j = k :=
  embed_injective d m (add_left_cancel ((hj 0).symm.trans (hk 0)))

end Green97CyclicTranslationCriterion
