import Green1DyadicWindowTransfers

/-! Maximum cardinality with a prescribed three-layer boundary. A positive score stores one plus the cardinality. -/

open Green1DyadicWindowTransfers

namespace Green1StateProfiles

abbrev State := Fin 512
abbrev Digit := Fin 8
abbrev Profile := State → ℕ

def predecessor (t : State) (h : Digit) : State :=
  ⟨t.val / 8 + 64*h.val, by have := t.isLt; have := h.isLt; omega⟩

def window (t : State) (h : Digit) : ℕ := t.val+512*h.val

def bonus (t : State) : ℕ := weight (t.val%8)

def gain (s : Profile) (t : State) (h : Digit) : ℕ :=
  if allowed (window t h) then lift (bonus t) (s (predecessor t h)) else 0

def peak (f : Digit → ℕ) : ℕ :=
  max (max (max (f 0) (f 1)) (max (f 2) (f 3)))
    (max (max (f 4) (f 5)) (max (f 6) (f 7)))

theorem peak_le {f : Digit → ℕ} {w : ℕ} : peak f ≤ w ↔ ∀ h, f h ≤ w := by
  simp only [peak, max_le_iff]
  constructor
  · intro h i
    fin_cases i <;> tauto
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩,⟨⟨h 4,h 5⟩,⟨h 6,h 7⟩⟩⟩

theorem peak_mem (f : Digit → ℕ) : ∃ h, f h = peak f := by
  by_contra! h
  have hl (i : Digit) : f i < peak f := lt_of_le_of_ne ((peak_le.mp le_rfl) i) (h i)
  have hz := hl 0
  have H : peak f ≤ peak f - 1 := peak_le.mpr (fun i => by have := hl i; omega)
  omega

def step (s : Profile) : Profile := fun t => peak (gain s t)

def scores : ℕ → Profile
  | 0 => fun t => if t=0 then 1 else 0
  | n+1 => step (scores n)

theorem step_lift (c : ℕ) (s : Profile) (t : State) :
    step (fun i => lift c (s i)) t = lift c (step s t) := by
  have he (h : Digit) : gain (fun i => lift c (s i)) t h = lift c (gain s t h) := by
    unfold gain
    split <;> simp [lift_commute, lift_zero]
  simp only [step, peak, he, lift_max]

end Green1StateProfiles
