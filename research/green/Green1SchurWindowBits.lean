import Green1DyadicWindowTransfers
import Green1StateProfiles

/-! Exact bit semantics of each forbidden Schur triple and the four-layer window. -/

open Green1DyadicWindowTransfers Green1StateProfiles

namespace Green1SchurWindowBits

theorem mask_present (w : ℕ) (i j k : Fin 12) :
    (w &&& tripleMask i j k) = tripleMask i j k ↔
    w.testBit i.val ∧ w.testBit j.val ∧ w.testBit k.val := by
  constructor
  · intro h
    have bit_at (q : Fin 12) (hq : (tripleMask i j k).testBit q.val = true) :
        w.testBit q.val = true := by
      have eq := congrArg (fun u : ℕ => u.testBit q.val) h
      simpa only [Nat.testBit_and, hq, Bool.and_true] using eq
    exact ⟨bit_at i (by simp [tripleMask,Nat.testBit_two_pow]),
      bit_at j (by simp [tripleMask,Nat.testBit_two_pow]),
      bit_at k (by simp [tripleMask,Nat.testBit_two_pow])⟩
  · rintro ⟨hi,hj,hk⟩
    apply Nat.eq_of_testBit_eq
    intro q
    simp only [Nat.testBit_and, tripleMask, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases a : i.val=q <;> by_cases b : j.val=q <;> by_cases c : k.val=q <;> simp_all

theorem allowed_iff (w : ℕ) : allowed w = true ↔
    ∀ i j k : Fin 12, slot i + slot j = slot k →
      w.testBit i.val → w.testBit j.val → ¬ w.testBit k.val := by
  simp only [allowed, List.all_eq_true, bne_iff_ne]
  constructor
  · intro H i j k e a b c
    exact H _ ((forbidden_exact _).mpr ⟨i,j,k,e,rfl⟩) ((mask_present _ _ _ _).mpr ⟨a,b,c⟩)
  · intro H m hm en
    obtain ⟨i,j,k,e,rfl⟩ := (forbidden_exact m).mp hm
    obtain ⟨a,b,c⟩ := (mask_present _ _ _ _).mp en
    exact H i j k e a b c

def digit4 (a b c d : Digit) (j : ℕ) : Digit :=
  match j with | 0 => a | 1 => b | 2 => c | _ => d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem extract : ∀ (a b c d : Digit) (i : Fin 12),
    (a.val+8*b.val+64*c.val+512*d.val).testBit i.val =
      (digit4 a b c d (i.val/3)).val.testBit (i.val%3) := by decide +kernel

end Green1SchurWindowBits
