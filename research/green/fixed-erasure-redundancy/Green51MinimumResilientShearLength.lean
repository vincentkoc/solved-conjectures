import Green51ShearInformationBound
import Green51ShortenedBCHShears
import Mathlib.Data.Nat.Log

/-! # Minimum erasure-resilient shear length and the odd-budget identity -/

open scoped Pointwise

open Filter Green51FibreBalance Green51ShortErasureBudgets Green51ShearErasureCodes
open scoped Classical

namespace Green51FixedErasureRedundancy

theorem square_le_two_pow {m : ℕ} (h : 4 ≤ m) : m^2≤2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ 2];nlinarith

theorem feasible_mono {n s d e : ℕ} (h : e≤d) : feasible n s d → feasible n s e := by
  rintro ⟨B,dist⟩
  exact ⟨B,fun φ non => h.trans_lt (dist φ non)⟩

theorem some_length (s d : ℕ) : ∃ n,feasible n s d := by
  let m := s+d+4
  refine ⟨s+d*m,feasible_mono (by omega : d≤2*d) (bch_upper (m:=m) (by dsimp [m];omega) ?_ le_rfl)⟩
  apply le_trans _ (square_le_two_pow (show 4 ≤ m by dsimp [m];omega))
  dsimp [m];nlinarith

noncomputable def width (s d : ℕ) : ℕ := sInf {n | feasible n s d}

theorem width_feasible (s d : ℕ) : feasible (width s d) s d := Nat.sInf_mem (some_length s d)

theorem width_le {n s d : ℕ} (good : feasible n s d) : width s d≤n := Nat.sInf_le good

theorem odd_width {s : ℕ} (positive : 0<s) (r : ℕ) : width s (2*r+1)=width s (2*r)+1 := by
  apply Nat.le_antisymm
  · exact width_le ((extend_even _ _ _).mp (width_feasible _ _))
  · have h := width_feasible s (2*r+1)
    cases eq : width s (2*r+1) with
    | zero =>
      rw [eq] at h
      have := singleton_bound positive h
      omega
    | succ n =>
      rw [eq] at h
      exact Nat.succ_le_succ (width_le ((extend_even _ _ _).mpr h))

theorem near_width (s r : ℕ) (room : r*(Nat.log 2 s+2) ≤ s) :
    width s (2*r) ≤ s+r*(Nat.log 2 s+2) := by
  apply width_le (bch_upper (m:=Nat.log 2 s+2) (by omega) ?_ le_rfl)
  have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) s
  have eq : 2^(Nat.log 2 s+2)=2^(Nat.log 2 s).succ*2 := pow_succ _ _
  rw [eq]
  omega

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.square_le_two_pow
#print axioms Green51FixedErasureRedundancy.feasible_mono
#print axioms Green51FixedErasureRedundancy.some_length
#print axioms Green51FixedErasureRedundancy.width
#print axioms Green51FixedErasureRedundancy.width_feasible
#print axioms Green51FixedErasureRedundancy.width_le
#print axioms Green51FixedErasureRedundancy.odd_width
#print axioms Green51FixedErasureRedundancy.near_width
