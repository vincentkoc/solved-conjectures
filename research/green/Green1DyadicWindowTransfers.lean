import Green1DyadicTowerEncoding

/-! Three layers of history suffice to test an extension for a Schur triple. -/

open Green1DyadicTowerEncoding

namespace Green1DyadicWindowTransfers

def slot (i : Fin 12) : ℕ := (2*(i.val%3)+1)*2^(i.val/3)

def tripleMask (i j k : Fin 12) : ℕ := 2^i.val ||| 2^j.val ||| 2^k.val

def forbidden : List ℕ := [9, 11, 14, 18, 21, 36, 67, 69, 72, 88, 112, 144, 168, 288, 518, 536, 552, 576, 704, 896, 1152, 1344, 2304]

theorem forbidden_exact (m : ℕ) : m ∈ forbidden ↔
    ∃ i j k : Fin 12, slot i + slot j = slot k ∧ tripleMask i j k = m := by
  have H : ∀ i j k : Fin 12, slot i + slot j = slot k → tripleMask i j k ∈ forbidden := by
    decide +kernel
  constructor
  · intro h
    have hh : ∀ mask ∈ forbidden, ∃ i j k : Fin 12, slot i + slot j = slot k ∧
        tripleMask i j k = mask := by decide +kernel
    exact hh m h
  · rintro ⟨i,j,k,e,rfl⟩
    exact H i j k e

def allowed (window : ℕ) : Bool := forbidden.all fun mask => (window &&& mask) != mask

def weight (bits : ℕ) : ℕ := bits%2 + bits/2%2 + bits/4%2

def lift (c w : ℕ) : ℕ := if w=0 then 0 else w+c

theorem lift_zero (c : ℕ) : lift c 0=0 := by simp [lift]

theorem lift_commute (c d w : ℕ) : lift c (lift d w) = lift d (lift c w) := by
  by_cases hw : w=0
  · simp [hw,lift]
  · simp [lift,hw,Nat.add_right_comm]

theorem lift_max (c u v : ℕ) : lift c (max u v) = max (lift c u) (lift c v) := by
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp_all [lift]

end Green1DyadicWindowTransfers
