import Mathlib

/-! Fibre coordinates for translations in a finite abelian extension. -/

namespace Green97TranslationFibres

variable {G H Q : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]

/-- A section of the quotient and coordinates on its kernel. No additive section is required. -/
structure Chart (G H Q : Type*) [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q] where
  proj : G →+ Q
  inc : H →+ G
  sec : Q → G
  proj_sec : ∀ q, proj (sec q) = q
  proj_inc : ∀ t, proj (inc t) = 0
  inj_inc : Function.Injective inc
  ker_inc : ∀ x, proj x = 0 → ∃ t, inc t = x

namespace Chart

variable (C : Chart G H Q)

theorem exists_coord (x : G) : ∃ t, C.sec (C.proj x) + C.inc t = x := by
  obtain ⟨t, ht⟩ := C.ker_inc (x - C.sec (C.proj x)) (by simp [C.proj_sec])
  exact ⟨t, by rw [ht]; abel⟩

noncomputable def fibre (x : G) : H := (C.exists_coord x).choose

theorem reconstruct (x : G) : C.sec (C.proj x) + C.inc (C.fibre x) = x :=
  (C.exists_coord x).choose_spec

theorem proj_pair (q : Q) (t : H) : C.proj (C.sec q + C.inc t) = q := by
  simp [C.proj_sec, C.proj_inc]

theorem fibre_pair (q : Q) (t : H) : C.fibre (C.sec q + C.inc t) = t := by
  apply C.inj_inc
  apply add_left_cancel (a := C.sec q)
  simpa only [C.proj_pair] using C.reconstruct (C.sec q + C.inc t)

theorem fibre_shift (x : G) (u : H) : C.fibre (x + C.inc u) = C.fibre x + u := by
  calc
    _ = C.fibre ((C.sec (C.proj x) + C.inc (C.fibre x)) + C.inc u) := by rw [C.reconstruct]
    _ = _ := by rw [add_assoc, ← map_add, C.fibre_pair]

def Respects (a : H →+ H) (f : G → G) : Prop :=
  ∀ x t, f (x + C.inc t) = f x + C.inc (a t)

def baseMap (f : G → G) (q : Q) : Q := C.proj (f (C.sec q))

theorem proj_apply {a : H →+ H} {f : G → G} (hf : C.Respects a f) (x : G) :
    C.proj (f x) = C.baseMap f (C.proj x) := by
  calc
    _ = C.proj (f (C.sec (C.proj x) + C.inc (C.fibre x))) := by rw [C.reconstruct]
    _ = _ := by rw [hf, map_add, C.proj_inc, add_zero]; rfl

/-- For an equivariant map, both the quotient map and the slope must be injective. -/
theorem injective_iff [Finite H] {a : H →+ H} {f : G → G} (hf : C.Respects a f) :
    Function.Injective f ↔ Function.Injective (C.baseMap f) ∧ Function.Injective a := by
  constructor
  · intro hi
    have ha : Function.Injective a := by
      intro u v huv
      apply C.inj_inc
      apply add_left_cancel (a := (0 : G))
      apply hi
      rw [hf, hf, huv]
    refine ⟨?_, ha⟩
    intro q r hqr
    obtain ⟨u, hu⟩ := C.ker_inc (f (C.sec q) - f (C.sec r)) (by
      rw [map_sub, sub_eq_zero]; exact hqr)
    obtain ⟨v, hv⟩ := (Finite.surjective_of_injective ha) u
    have e : C.sec q = C.sec r + C.inc v := hi (by rw [hf, hv, hu]; abel)
    simpa only [C.proj_sec, C.proj_pair] using congrArg C.proj e
  · rintro ⟨hb, ha⟩ x y hxy
    have hp : C.proj x = C.proj y := hb (by rw [← C.proj_apply hf, ← C.proj_apply hf, hxy])
    have eqv : f (C.sec (C.proj y)) + C.inc (a (C.fibre x)) =
        f (C.sec (C.proj y)) + C.inc (a (C.fibre y)) := by
      calc
        _ = f (C.sec (C.proj x) + C.inc (C.fibre x)) := by rw [hf, hp]
        _ = f (C.sec (C.proj y) + C.inc (C.fibre y)) := by simpa only [C.reconstruct] using hxy
        _ = _ := hf _ _
    have ht := ha (C.inj_inc (add_left_cancel eqv))
    calc
      x = C.sec (C.proj x) + C.inc (C.fibre x) := (C.reconstruct x).symm
      _ = y := by rw [hp, ht, C.reconstruct]

end Chart

end Green97TranslationFibres
