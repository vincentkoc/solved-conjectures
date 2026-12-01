import Green97CyclicTranslationCriterion

/-! The order of the translation stabilizer is detected by individual row steps. -/

namespace Green97RowTranslationSubgroup

open Green97CyclicFibreChart Green97CyclicTranslationCriterion

variable {G : Type*} [AddCommGroup G]

def Period (f : G → G) (a b : G) : Prop := ∀ x, f (x+a) = f x+b

theorem period_add {f : G → G} {a b c e : G} (h : Period f a b) (j : Period f c e) :
    Period f (a+c) (b+e) := by
  intro x
  rw [← add_assoc, j _, h _, add_assoc]

theorem period_neg {f : G → G} {a b : G} (h : Period f a b) : Period f (-a) (-b) := by
  intro x
  have he := h (x + -a)
  rw [show x + -a + a = x by abel] at he
  rw [he]; abel

theorem period_nsmul {f : G → G} {a b : G} (h : Period f a b) (u : ℕ) : Period f (u • a) (u • b) := by
  induction u with
  | zero => intro x; simp
  | succ u ih => simpa only [succ_nsmul] using period_add ih h

theorem unique_column {f : G → G} {a b e : G} (h : Period f a b) (j : Period f a e) : b = e :=
  add_left_cancel ((h 0).symm.trans (j 0))

/-- The horizontal projection is injective on a graph's translation stabilizer. -/
def rowGroup (f : G → G) : AddSubgroup G where
  carrier := {a | ∃ b, Period f a b}
  zero_mem' := ⟨0, by intro x; simp⟩
  add_mem' := fun ⟨b, h⟩ ⟨e, j⟩ ↦ ⟨b+e, period_add h j⟩
  neg_mem' := fun ⟨b, h⟩ ↦ ⟨-b, period_neg h⟩

variable (d m : ℕ) [NeZero d] [NeZero m]

theorem mem_iff_order (S : AddSubgroup (ZMod (d*m))) :
    (d : ZMod (d*m)) ∈ S ↔ m ∣ Nat.card S := by
  constructor
  · intro hd
    have h := S.addOrderOf_dvd_natCard hd
    rwa [ZMod.addOrderOf_coe _ (NeZero.ne (d*m)), Nat.gcd_eq_right (dvd_mul_right d m),
      Nat.mul_div_cancel_left _ (NeZero.pos d)] at h
  · rintro ⟨t, ht⟩
    have he : S.index * (m*t) = d*m := by
      rw [← ht, S.index_mul_card, Nat.card_zmod]
    have hd : S.index * t = d := Nat.eq_of_mul_eq_mul_right (NeZero.pos m)
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using he)
    have h := S.nsmul_mem (S.nsmul_index_mem (1 : ZMod (d*m))) t
    rw [← mul_nsmul, hd, Nat.smul_one_eq_cast] at h
    exact h

theorem mem_iff_shift (f : ZMod (d*m) → ZMod (d*m)) :
    (d : ZMod (d*m)) ∈ rowGroup f ↔ ∃ k : ZMod m, Shift d m f k := by
  constructor
  · rintro ⟨b, hb⟩
    have hz : m • (d : ZMod (d*m)) = 0 := by
      rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ZMod.natCast_self]
    have zero : m • b = 0 := by
      apply unique_column (f := f) (a := 0)
      · simpa only [hz] using period_nsmul hb m
      · intro x; simp
    have dv : d ∣ b.val := by
      have aux : ((m*b.val : ℕ) : ZMod (d*m)) = 0 := by
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using zero
      have hh := (ZMod.natCast_eq_zero_iff _ _).mp aux
      exact Nat.dvd_of_mul_dvd_mul_left (NeZero.pos m) ((mul_comm m d).dvd.trans hh)
    obtain ⟨u, hu⟩ := dv
    have hv : embed d m (u : ZMod m) = b := by
      rw [embed_nat, ← hu, ZMod.natCast_zmod_val]
    exact ⟨(u : ZMod m), by intro x; rw [hv]; exact hb x⟩
  · rintro ⟨k, hk⟩
    exact ⟨embed d m k, hk⟩

end Green97RowTranslationSubgroup
