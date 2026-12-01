import Green1DyadicBoundaryStates
import Green1SchurWindowBits

/-! Translating the four-layer bit test to an equality of positive integers. -/

open Green1DyadicSchurWindows Green1DyadicTowerEncoding Green1DyadicWindowTransfers
open Green1StateProfiles Green1DyadicBoundaryStates Green1SchurWindowBits

namespace Green1DyadicLocalCoordinates

def axis (p : Fin 12) : Fin 3 := ⟨p.val%3,Nat.mod_lt _ (by decide)⟩

def denote (t : ℕ) (p : Fin 12) : ℕ := value (t+p.val/3,axis p)

theorem scaled (t : ℕ) (p : Fin 12) : denote t p = 2^t*slot p := by
  simp only [denote,value,axis,slot,pow_add]
  ring

def offset (t i : ℕ) (b : Fin 3) (h : i ≤ t+3) : Fin 12 :=
  ⟨3*(i-t)+b.val, by have := b.isLt; omega⟩

theorem offset_eq {t i : ℕ} (b : Fin 3) (lo : t ≤ i) (hi : i ≤ t+3) :
    denote t (offset t i b hi) = value (i,b) := by
  apply congrArg value
  apply Prod.ext
  · change t+(3*(i-t)+b.val)/3=i
    have := b.isLt
    omega
  · apply Fin.ext
    change (3*(i-t)+b.val)%3=b.val
    have := b.isLt
    omega

theorem located (i j k : ℕ) (a b c : Fin 3) (e : value (i,a)+value (j,b)=value (k,c)) :
    ∃ t, ∃ p q r : Fin 12, slot p + slot q = slot r ∧
      denote t p=value (i,a) ∧ denote t q=value (j,b) ∧ denote t r=value (k,c) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  obtain ⟨t,ia,ja,ka,ib,jb,kb⟩ := four_layers (a := 2*a.val+1) (b := 2*b.val+1)
    (c := 2*c.val+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e
  let p := offset t i a ib
  let q := offset t j b jb
  let r := offset t k c kb
  have hp := offset_eq a ia ib
  have hq := offset_eq b ja jb
  have hr := offset_eq c ka kb
  refine ⟨t,p,q,r,?_,hp,hq,hr⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t)
  rw [Nat.mul_add, ← scaled, ← scaled, ← scaled, hp, hq, hr]
  exact e

theorem bit_at (w : List Digit) (t : ℕ) (p : Fin 12) :
    (block (w.drop t)).testBit p.val = (atLayer w (t+p.val/3)).val.testBit (axis p).val := by
  let z := w.drop t
  change ((atLayer z 0).val+8*(atLayer z 1).val+64*(atLayer z 2).val+512*(atLayer z 3).val).testBit p.val = _
  rw [extract]
  have hh : digit4 (atLayer z 0) (atLayer z 1) (atLayer z 2) (atLayer z 3) (p.val/3) = atLayer z (p.val/3) := by
    have ub : p.val/3 < 4 := by have := p.isLt; omega
    interval_cases h : p.val/3 <;> rfl
  rw [hh,atLayer_drop]
  rfl

end Green1DyadicLocalCoordinates
