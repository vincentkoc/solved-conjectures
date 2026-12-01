import Mathlib

namespace Green2FiniteDoublingMultiplicity

theorem slice_card {h a : ℕ} [NeZero h] (ha : 0 < a)
    (R : Finset (ZMod h)) (b : ZMod h) :
    (R.filter fun x => (a : ZMod h) * x = b).card ≤ a := by
  let U := R.filter fun x => (a : ZMod h) * x = b
  let f := fun x : ZMod h => a * x.val / h
  have hpos : 0 < h := NeZero.pos _
  have hr (x : ZMod h) (hx : x ∈ U) : a * x.val % h = b.val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, (Finset.mem_filter.mp hx).2]
  have hi : Set.InjOn f (↑U : Set (ZMod h)) := by
    intro x hx y hy he
    have m := (hr x hx).trans (hr y hy).symm
    have e : a * x.val / h = a * y.val / h := he
    have ex := Nat.mod_add_div (a*x.val) h
    have ey := Nat.mod_add_div (a*y.val) h
    rw [m,e] at ex
    exact ZMod.val_injective h (Nat.eq_of_mul_eq_mul_left ha (ex.symm.trans ey))
  have hs : U.image f ⊆ Finset.range a := by
    intro _ hx
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    exact Nat.mul_lt_mul_of_pos_left x.val_lt ha
  calc
    U.card = (U.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (Finset.range a).card := Finset.card_le_card hs
    _ = a := Finset.card_range _

theorem odd_slice_card {h : ℕ} (hh : Odd h) (R : Finset (ZMod h)) (b : ZMod h) :
    (R.filter fun x => (2 : ZMod h) * x = b).card ≤ 1 := by
  have hu : IsUnit (2 : ZMod h) := (ZMod.isUnit_iff_coprime 2 h).mpr
    (Nat.coprime_two_left.mpr hh)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hu.mul_right_inj.mp ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem count_fibres {α β γ : Type*} [DecidableEq γ]
    (R : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) (D : ℕ)
    (hd : ∀ b ∈ B, (R.filter fun x => f x = g b).card ≤ D) :
    ∑ x ∈ R, (B.filter fun b => g b = f x).card ≤ D * B.card := by
  classical
  calc
    _ = ∑ x ∈ R, ∑ b ∈ B, if f x = g b then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, eq_comm]
    _ = ∑ b ∈ B, ∑ x ∈ R, if f x = g b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, (R.filter fun x => f x = g b).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ _ ∈ B, D := Finset.sum_le_sum hd
    _ = _ := by simp [mul_comm]

end Green2FiniteDoublingMultiplicity
