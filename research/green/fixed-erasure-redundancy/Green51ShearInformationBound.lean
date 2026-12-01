import Green51ParityExtendedShears
import Green51ErasureHammingPacking

/-! # Necessary redundancy in terms of the number of surviving labels -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShortErasureBudgets Green51ShearErasureCodes
open scoped Classical

namespace Green51FixedErasureRedundancy

theorem puncture {n s d : ℕ} (good : feasible (n+1) s (d+1)) : feasible n s d := by
  obtain ⟨C,dist⟩ := good
  let B := fun i : Fin n => C i.succ
  have eq : C=Fin.cons (C 0) B := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  refine ⟨B,?_⟩
  intro φ non
  have h := dist φ non
  rw [eq,prefix_weight] at h
  split at h <;> omega

theorem singleton_bound {n s d : ℕ} (pos : 0<s) (good : feasible n s d) : s+d≤n := by
  induction d generalizing n with
  | zero => simpa using (no_erasure n s).mp good
  | succ d ih =>
    cases n with
    | zero => have := ((matrix_iff_checks 0 s (d+1)).mp good).1;omega
    | succ n => have := ih (puncture good);omega

theorem information_bound {n s r : ℕ} (pos : 0<s) (good : feasible n s (2*r)) :
    s^r≤r.factorial*2^(n-s) := by
  have size := singleton_bound pos good
  have lo := Nat.pow_sub_le_descFactorial n r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at lo
  have count : n.choose r≤volume n r := single_le_sum (fun i _ => Nat.zero_le (n.choose i)) (mem_range.mpr (show r<r+1 by omega))
  calc
    _ ≤ (n+1-r)^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ r.factorial*n.choose r := lo
    _ ≤ _ := Nat.mul_le_mul_left _ (count.trans (hamming_bound good))

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.puncture
#print axioms Green51FixedErasureRedundancy.singleton_bound
#print axioms Green51FixedErasureRedundancy.information_bound
