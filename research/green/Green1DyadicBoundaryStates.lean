import Green1StateProfiles

/-! Reading a list from its lowest layer yields exactly the boundary transition used by the profile. -/

open Green1DyadicWindowTransfers Green1StateProfiles

namespace Green1DyadicBoundaryStates

def atLayer (w : List Digit) (i : ℕ) : Digit := (w[i]?).getD 0

theorem atLayer_drop (w : List Digit) (t i : ℕ) :
    atLayer (w.drop t) i = atLayer w (t+i) := by simp [atLayer, List.getElem?_drop]

def pack (a b c : Digit) : State := ⟨a.val+8*b.val+64*c.val, by
  have := a.isLt; have := b.isLt; have := c.isLt; omega⟩

def front (w : List Digit) : State := pack (atLayer w 0) (atLayer w 1) (atLayer w 2)

def block (w : List Digit) : ℕ := (front w).val + 512*(atLayer w 3).val

theorem front_cons (a : Digit) (w : List Digit) :
    front (a::w) = pack a (atLayer w 0) (atLayer w 1) := rfl

theorem block_cons (a : Digit) (w : List Digit) :
    block (a::w) = window (front (a::w)) (atLayer w 2) := rfl

theorem pred_cons (a : Digit) (w : List Digit) :
    predecessor (front (a::w)) (atLayer w 2) = front w := by
  apply Fin.ext
  change (a.val+8*(atLayer w 0).val+64*(atLayer w 1).val)/8+64*(atLayer w 2).val = _
  simp only [front,pack]
  have := a.isLt
  omega

theorem bonus_cons (a : Digit) (w : List Digit) : bonus (front (a::w)) = weight a.val := by
  apply congrArg weight
  change (a.val+8*(atLayer w 0).val+64*(atLayer w 1).val)%8 = a.val
  have := a.isLt
  omega

def low (t : State) : Digit := ⟨t.val%8, Nat.mod_lt _ (by decide)⟩

theorem rebuild {w : List Digit} {t : State} {h : Digit} (hp : front w=predecessor t h) :
    front (low t::w)=t ∧ atLayer w 2=h := by
  have e := congrArg Fin.val hp
  change (atLayer w 0).val+8*(atLayer w 1).val+64*(atLayer w 2).val=t.val/8+64*h.val at e
  have := (atLayer w 0).isLt; have := (atLayer w 1).isLt
  have := t.isLt
  constructor
  · apply Fin.ext
    change t.val%8+8*(atLayer w 0).val+64*(atLayer w 1).val=t.val
    omega
  · apply Fin.ext
    omega

def Legal : List Digit → Prop
  | [] => True
  | a::w => allowed (block (a::w)) = true ∧ Legal w

def size : List Digit → ℕ
  | [] => 0
  | a::w => weight a.val + size w

theorem legal_iff (w : List Digit) : Legal w ↔ ∀ t : ℕ, allowed (block (w.drop t)) = true := by
  induction w with
  | nil => simp [Legal, show allowed (block []) = true by decide]
  | cons a w ih =>
    constructor
    · intro H t
      cases t with
      | zero => exact H.1
      | succ t => exact ih.mp H.2 t
    · intro H
      exact ⟨H 0, ih.mpr (fun t => H (t+1))⟩

end Green1DyadicBoundaryStates
