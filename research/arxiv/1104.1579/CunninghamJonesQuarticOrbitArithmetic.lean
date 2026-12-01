import CunninghamJonesQuarticPeriodChecks
import Mathlib.Dynamics.PeriodicPts.Defs

/-! An orbit certificate checks scalar remainders at every exponent using congruences. -/
namespace CunninghamChain.JonesQuarticTest
open Function
abbrev Congruences := List (ℕ × List ℕ)

def admissible (bank : Congruences) (n : ℕ) : Bool :=
  bank.all fun row => !row.2.contains (n%row.1)

def covered (bank : Congruences) (T j : ℕ) : Bool :=
  bank.any fun row => T%row.1 == 0 && row.2.contains (j%row.1)

theorem uncovered_of_admissible {bank : Congruences} {n T : ℕ} (ok : admissible bank n = true) :
    covered bank T (n%T) ≠ true := by
  intro h
  obtain ⟨row,mem,claim⟩:=List.any_eq_true.mp h
  have no:=List.all_eq_true.mp ok row mem
  simp only [Bool.and_eq_true] at claim
  have bits:=claim
  have dv : row.1 ∣ T := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp bits.1)
  have bad:=bits.2
  rw [Nat.mod_mod_of_dvd n dv] at bad
  rw [bad] at no
  contradiction

def walk (bank : Congruences) (a b c d : ZMod 7) (T : ℕ) :
    ℕ → ℕ → Four (ZMod 7) → Bool
  | 0,_,s => decide (s=(0,0,0,0))
  | k+1,j,s => (excluded s || covered bank T j) && walk bank a b c d T k (j+1) (step a b c d s)

theorem walk_sound (bank : Congruences) (a b c d : ZMod 7) (T k j : ℕ) (s : Four (ZMod 7))
    (ok : walk bank a b c d T k j s = true) :
    (step a b c d)^[k] s=(0,0,0,0) ∧
      ∀ i<k, excluded ((step a b c d)^[i] s) = true ∨ covered bank T (j+i) = true := by
  induction k generalizing j s with
  | zero => simpa [walk] using ok
  | succ k ih =>
    change ((_ || _) && _) = true at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
    have bits := ok
    obtain ⟨last,all⟩ := ih (j+1) (step a b c d s) bits.2
    refine ⟨by simpa only [iterate_succ_apply] using last,?_⟩
    intro i hi
    cases i with
    | zero => simpa using bits.1
    | succ i =>
      have atI := all i (by omega)
      simpa only [iterate_succ_apply,show j+(i+1)=j+1+i by omega] using atI

theorem state_iterates (a b c d : ZMod 7) (n : ℕ) :
    remainderState a b c d n = (step a b c d)^[n] (0,0,0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [remainderState,iterate_succ_apply',ih]

theorem orbit_excludes {bank : Congruences} {a b c d : ZMod 7} {T n : ℕ} (pos : 0<T)
    (ok : walk bank a b c d T T 0 (0,0,0,0) = true) (good : admissible bank n = true) :
    excluded (remainderState a b c d n)=true := by
  obtain ⟨ret,tests⟩:=walk_sound bank a b c d T T 0 _ ok
  have per : IsPeriodicPt (step a b c d) T (0,0,0,0) := ret
  have allowed:=tests (n%T) (Nat.mod_lt _ pos)
  rw [zero_add] at allowed
  rw [state_iterates,←per.iterate_mod_apply n]
  exact allowed.resolve_right (uncovered_of_admissible good)

#print axioms orbit_excludes
end CunninghamChain.JonesQuarticTest
