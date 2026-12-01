import PittelFullSupport

/-! If workers shared between distinct firms' rank lists have only one possible name,
the common worker breaks the only possible tie. -/

set_option pp.fullNames true

namespace Arxiv.«1701.08900».RankPatterns

def PrivateExcept {n : ℕ} {W : Type*} (r : Rows n W) (a : W) : Prop :=
  ∀ i j k l, r i j=r k l → i≠k → r i j=a

theorem skipped_shared {n : ℕ} {W : Type*} {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) {w : W → Equiv.Perm (Fin n)} {s : Fin n → Fin n}
    (hs : Valid r w s) {i j : Fin n} (h : j<s i) : r i j=a := by
  obtain ⟨k,hk,_⟩ := hs.2 i j h
  apply hp i j k (s k) hk.symm
  rintro rfl
  exact h.ne ((r i).injective hk.symm)

theorem slot_le_one {n : ℕ} {W : Type*} {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) {w : W → Equiv.Perm (Fin n)} {s : Fin n → Fin n}
    (hs : Valid r w s) (i : Fin n) : (s i).val≤1 := by
  by_contra! h
  let j : Fin n := ⟨1,lt_trans h (s i).isLt⟩
  have h₀ : firstSlots i < s i := by change 0 < (s i).val; omega
  have h₁ : j < s i := h
  have eq := (r i).injective ((skipped_shared hp hs h₀).trans (skipped_shared hp hs h₁).symm)
  have := congrArg Fin.val eq
  change 0=1 at this
  contradiction

theorem private_first {n : ℕ} {W : Type*} {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) {w : W → Equiv.Perm (Fin n)} {s : Fin n → Fin n}
    (hs : Valid r w s) {i : Fin n} (h : r i (firstSlots i)≠a) : s i=firstSlots i := by
  by_contra he
  have hl : firstSlots i<s i := by
    change 0<(s i).val
    exact Nat.pos_of_ne_zero (fun hz => he (Fin.ext hz))
  exact h (skipped_shared hp hs hl)

theorem assigned_shared_first {n : ℕ} {W : Type*} {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) {w : W → Equiv.Perm (Fin n)} {s : Fin n → Fin n}
    (hs : Valid r w s) {i : Fin n} (h : r i (s i)=a) : s i=firstSlots i := by
  by_contra he
  have hl : firstSlots i<s i := Nat.pos_of_ne_zero (fun hz => he (Fin.ext hz))
  exact hl.ne ((r i).injective ((skipped_shared hp hs hl).trans h.symm))

theorem winner_at_first {n : ℕ} {W : Type*} {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) {w : W → Equiv.Perm (Fin n)} {s : Fin n → Fin n}
    (hs : Valid r w s) {winner : Fin n} (hw : r winner (firstSlots winner)=a)
    (best : ∀ i, r i (firstSlots i)=a → w a winner ≤ w a i) : s winner=firstSlots winner := by
  by_contra he
  have hl : firstSlots winner<s winner := Nat.pos_of_ne_zero (fun hz => he (Fin.ext hz))
  obtain ⟨k,hk,hkw⟩ := hs.2 winner (firstSlots winner) hl
  rw [hw] at hk hkw
  have hfirst := assigned_shared_first hp hs hk
  rw [hfirst] at hk
  have eq := (w a).injective (le_antisymm hkw (best k hk))
  subst k
  exact he hfirst

#print axioms Arxiv.«1701.08900».RankPatterns.slot_le_one
#print axioms Arxiv.«1701.08900».RankPatterns.winner_at_first

end Arxiv.«1701.08900».RankPatterns
