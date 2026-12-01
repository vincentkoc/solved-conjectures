import FormalConjectures.Wikipedia.Gilbreath

/-! Reduction of the interior of the actual prime-difference triangle modulo four. -/
namespace Gilbreath.ColumnResidues

def triangle (x : ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | 0,n => x n
  | k+1,n => triangle x k n+triangle x k (n+1)

noncomputable def primeBits (n : ℕ) : ZMod 2 := (Nat.nth Nat.Prime (n+1)/2 : ℕ)

private theorem half_difference (a b : ℕ) (par : a%2=b%2) :
    let c := ((a : ℤ)-(b : ℤ)).natAbs
    c%2=0 ∧ (c/2)%2=(b/2+a/2)%2 := by
  by_cases h : b ≤ a
  · rw [← Int.ofNat_sub h]
    simp only [Int.natAbs_natCast]
    omega
  · have e : (a : ℤ)-(b : ℤ) = -((b-a : ℕ) : ℤ) := by omega
    rw [e,Int.natAbs_neg,Int.natAbs_natCast]
    omega

private theorem prime_parity (n : ℕ) : Nat.nth Nat.Prime (n+1)%2=1 := by
  have h : 2 < Nat.nth Nat.Prime (n+1) := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < n+1)
  have prime : (Nat.nth Nat.Prime (n+1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n+1)
  obtain ⟨j,hj⟩ := prime.odd_of_ne_two h.ne'
  omega

theorem interior (k n : ℕ) :
    d k (n+1)%2=(if k=0 then 1 else 0) ∧
      ((d k (n+1)/2 : ℕ) : ZMod 2)=triangle primeBits k n := by
  induction k generalizing n with
  | zero => exact ⟨prime_parity n,rfl⟩
  | succ k ih =>
    have h := half_difference (d k (n+1+1)) (d k (n+1)) ((ih (n+1)).1.trans (ih n).1.symm)
    refine ⟨h.1,?_⟩
    rw [triangle,← (ih n).2,← (ih (n+1)).2,← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff' ..).mpr h.2

#print axioms Gilbreath.ColumnResidues.interior
end Gilbreath.ColumnResidues
