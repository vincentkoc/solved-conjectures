import HosoyaPrimeAtomLocalTest

/-! The unit atom has an explicit obstruction depending only on the
shift, offset, and stride modulo twelve. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset ShiftedGcdLaw

def localValue (c r d a : ℕ) :=
  (Nat.gcd 12 ((a+c)%12)).gcd (lucasFibonacciSum ((r+d*(a+c))%12))

theorem at_twelve (c r d a : ℕ) :
    clipped 12 c r d a=localValue (c%12) (r%12) (d%12) a := by
  let m := Nat.gcd 12 (a+c)
  have per : Function.Periodic (fun z => m.gcd (lucasFibonacciSum z)) 12 := by
    intro z
    have iff (h : ℕ) : h∣m.gcd (lucasFibonacciSum (z+12)) ↔ h∣m.gcd (lucasFibonacciSum z) := by
      simp only [Nat.dvd_gcd_iff]
      apply and_congr_right
      intro hm
      exact lucasFibonacciSum_dvd_shift_iff ((hm.trans (Nat.gcd_dvd_left ..)).trans (by decide : 12∣Nat.fib 12))
    exact Nat.dvd_antisymm ((iff _).mp (dvd_refl _)) ((iff _).mpr (dvd_refl _))
  have ca := (Nat.ModEq.refl (n:=12) a).add (Nat.mod_modEq c 12)
  have ix := (Nat.mod_modEq r 12).add ((Nat.mod_modEq d 12).mul ca)
  have gc : Nat.gcd 12 ((a+c)%12)=m := by
    simpa only [m,Nat.gcd_comm 12] using (Nat.mod_modEq (a+c) 12).gcd_eq
  calc
    _ = m.gcd (lucasFibonacciSum (r+d*(a+c))) := (Nat.gcd_assoc ..).symm
    _ = m.gcd (lucasFibonacciSum ((r+d*(a+c))%12)) := (per.map_mod_nat _).symm
    _ = _ := by
      change (a+c%12)%12=(a+c)%12 at ca
      change (r%12+d%12*(a+c%12))%12=(r+d*(a+c))%12 at ix
      rw [localValue,ca,ix,gc]

/-- Either two divides both entries for every reduced seed, or two and
three between them cover all four units modulo twelve. -/
def blocked (c r d : ℕ) : Prop := c%2=1 ∧ ((d%3=0 ∧ r%3=1) ∨
  (c%3≠0 ∧ d%2=0 ∧ d%3≠0 ∧ (r+2*c*d)%3=1 ∧ r%4=3))

theorem blocked_mod (c r d : ℕ) : blocked (c%12) (r%12) (d%12) ↔ blocked c r d := by
  have mod3 (n : ℕ) : n%12 ≡ n [MOD 3] := (Nat.mod_modEq n 12).of_dvd (by decide)
  have ix := (mod3 r).add (((Nat.ModEq.refl (n:=3) 2).mul (mod3 c)).mul (mod3 d))
  change (r%12+2*(c%12)*(d%12))%3=(r+2*c*d)%3 at ix
  simp only [blocked,ix,Nat.mod_mod_of_dvd _ (by decide : 2∣12),
    Nat.mod_mod_of_dvd _ (by decide : 3∣12),Nat.mod_mod_of_dvd _ (by decide : 4∣12)]

private def hasUnit (c r d : ℕ) : Prop := ∃ a : Fin 12, a.val.Coprime 12 ∧ localValue c r d a=1

private instance (c r d : ℕ) : Decidable (blocked c r d) := by unfold blocked;infer_instance
private instance (c r d : ℕ) : Decidable (hasUnit c r d) := by unfold hasUnit;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem twelve_table : ∀ c r d : Fin 12, hasUnit c r d ↔ ¬blocked c r d := by decide

theorem unit_test (c r d : ℕ) :
    (admissible 12 c r d 1).Nonempty ↔ ¬blocked c r d := by
  rw [←blocked_mod c r d]
  let v (n : ℕ) : Fin 12 := ⟨n%12,Nat.mod_lt _ (by decide)⟩
  rw [←twelve_table (v c) (v r) (v d)]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨lt,unit,h⟩ := mem_filter.mp ha
    exact ⟨⟨a,mem_range.mp lt⟩,unit,(at_twelve c r d a).symm.trans h⟩
  · rintro ⟨a,unit,h⟩
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr a.isLt,unit,(at_twelve c r d a).trans h⟩⟩

#print axioms at_twelve
#print axioms unit_test
end Arxiv.«2211.10788».PrimeGcdAtoms
