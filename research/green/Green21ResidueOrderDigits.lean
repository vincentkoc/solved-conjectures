import Green21ExactDyadicOrder
import Mathlib.Data.ZMod.Basic

/-! # Odd units of residue representatives and their low digits -/

namespace Green21ResidueOrderDigits

open Green21ExactDyadicOrder

noncomputable def oddUnit (x : ℤ) : ℤ :=
  if h : x=0 then 1 else Classical.choose (unit_factor h)

theorem odd (x : ℤ) : ¬2∣oddUnit x := by
  by_cases h : x=0
  · norm_num [oddUnit,h]
  · simpa [oddUnit,h] using (Classical.choose_spec (unit_factor h)).2

theorem factor {x : ℤ} (h : x≠0) : x=(2:ℤ)^(ord x)*oddUnit x := by
  simpa [oddUnit,h] using (Classical.choose_spec (unit_factor h)).1

theorem level_lt {r : ℕ} (x : ZMod (2^r)) (h : x.val≠0) : ord (x.val:ℤ)<r := by
  have small : (x.val:ℤ)<(2:ℤ)^r := by exact_mod_cast x.val_lt
  by_contra! hr
  have dv : (2:ℤ)^r∣(x.val:ℤ) := divides.mpr (Or.inr hr)
  have pos : 0<(x.val:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact (not_le.mpr small) (Int.le_of_dvd pos dv)

def digit {L : ℕ} (x : ℤ) : ZMod (2^L) := x

theorem agree {L : ℕ} {u w : ℤ} (h : digit (L := L) u=digit w) :
    (2:ℤ)^L ∣ u-w := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub w u (2^L)).mp h.symm
  simpa using hd

end Green21ResidueOrderDigits

#print axioms Green21ResidueOrderDigits.level_lt
