import Green97TranslationFibres

/-! The subgroup of multiples of `d` in the cyclic group of order `d * m`. -/

namespace Green97CyclicFibreChart

open Green97TranslationFibres

variable (d m : ℕ) [NeZero d] [NeZero m]

/-- Multiplication by the row step embeds the cyclic group of shifts, also at nonsplit moduli. -/
def embed : ZMod m →+ ZMod (d * m) :=
  ZMod.lift m ⟨(AddMonoidHom.mulLeft (d : ZMod (d * m))).comp (Int.castAddHom _), by
    change (d : ZMod (d * m)) * ((m : ℤ) : ZMod (d * m)) = 0
    push_cast
    rw [← Nat.cast_mul, ZMod.natCast_self]⟩

omit [NeZero d] [NeZero m] in
theorem embed_nat (t : ℕ) : embed d m (t : ZMod m) = ((d * t : ℕ) : ZMod (d * m)) := by
  unfold embed
  rw [← Int.cast_natCast (R := ZMod m) t, ZMod.lift_coe]
  simp [Nat.cast_mul]

def reduce : ZMod (d * m) →+* ZMod d := ZMod.castHom (dvd_mul_right d m) _

theorem embed_injective : Function.Injective (embed d m) := by
  intro x y h
  have hh : ((d * x.val : ℕ) : ZMod (d * m)) = ((d * y.val : ℕ) : ZMod (d * m)) := by
    simpa only [← embed_nat, ZMod.natCast_zmod_val] using h
  have hh' := Nat.ModEq.mul_left_cancel' (NeZero.ne d)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh)
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh'

omit [NeZero d] in
theorem reduce_embed (t : ZMod m) : reduce d m (embed d m t) = 0 := by
  obtain ⟨v, rfl⟩ := (show ∃ v : ℕ, (v : ZMod m) = t from ⟨_, ZMod.natCast_zmod_val t⟩)
  rw [embed_nat, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem kernel_covered (x : ZMod (d * m)) (hx : reduce d m x = 0) :
    ∃ t, embed d m t = x := by
  obtain ⟨v, rfl⟩ := (show ∃ v : ℕ, (v : ZMod (d * m)) = x from ⟨_, ZMod.natCast_zmod_val x⟩)
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨t, rfl⟩ := hx
  exact ⟨(t : ZMod m), embed_nat d m t⟩

def chart : Chart (ZMod (d * m)) (ZMod m) (ZMod d) where
  proj := (reduce d m).toAddMonoidHom
  inc := embed d m
  sec q := (q.val : ZMod (d * m))
  proj_sec q := by change reduce d m _ = _; rw [map_natCast, ZMod.natCast_zmod_val]
  proj_inc := reduce_embed d m
  inj_inc := embed_injective d m
  ker_inc := kernel_covered d m

end Green97CyclicFibreChart
