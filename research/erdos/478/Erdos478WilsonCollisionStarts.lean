import Erdos478SpacingCertificate
import Erdos478FactorialEndpointCounts
import Erdos478ReflectedParityValues

/-! Wilson reflection preserves the eligible starting indices of every even factorial gap. -/
namespace Erdos478.RobustHalves
open Finset PrimeSpacing SplittingDensity

noncomputable def starts (k p : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 p).filter fun i => Collision p i k

theorem mem_starts {k p i : ℕ} : i ∈ starts k p ↔ Collision p i k := by
  classical
  unfold starts
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨mem_Ico.mpr ⟨h.1,by have := h.2.2.1; omega⟩,h⟩⟩

theorem starts_count {p k : ℕ} (hk : 0 < k) : (starts k p).card = (endpoints k p).card := by
  classical
  apply card_nbij' (fun i => i + k) (fun j => j - k)
  · intro i hi
    obtain ⟨low,_,high,eq⟩ := mem_starts.mp hi
    change i + k ∈ endpoints k p
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,high⟩,by simpa using eq⟩
  · intro j hj
    obtain ⟨range,eq⟩ := mem_filter.mp hj
    obtain ⟨low,high⟩ := mem_Ico.mp range
    change j - k ∈ starts k p
    apply mem_starts.mpr
    exact ⟨by omega,hk,by omega,by simpa [Nat.sub_add_cancel (by omega : k ≤ j)] using eq⟩
  · intro i _
    exact Nat.add_sub_cancel i k
  · intro j hj
    have low : k + 1 ≤ j := (mem_Ico.mp (mem_filter.mp hj).1).1
    exact Nat.sub_add_cancel (by omega)

theorem reflect_start {p k i : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (even : Even k)
    (bound : k.factorial < p) (hit : i ∈ starts k p) : p - 1 - (i + k) ∈ starts k p := by
  obtain ⟨low,_,high,eq⟩ := mem_starts.mp hit
  have prime : p.Prime := Fact.out
  have f := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr eq
  have left := ParityProducts.reflected_factorials (p := p) i (by omega)
  have right := ParityProducts.reflected_factorials (p := p) (i + k) high
  rw [show i + k + 1 = (i + 1) + k by omega,pow_add,even.neg_one_pow,mul_one,← f] at right
  have nz : (i.factorial : ZMod p) ≠ 0 := by
    intro zero
    rw [zero,zero_mul] at left
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) left.symm
  have back := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (mul_left_cancel₀ nz (right.trans left.symm))
  have ends : p - 1 - (i + k) + k = p - 1 - i := by omega
  rw [← ends] at back
  have positive : 0 < p - 1 - (i + k) := by
    by_contra! bad
    have zero : p - 1 - (i + k) = 0 := by omega
    rw [zero,zero_add,Nat.factorial_zero,Nat.mod_eq_of_lt prime.one_lt,Nat.mod_eq_of_lt bound] at back
    exact (Nat.one_lt_factorial.mpr hk).ne back
  exact mem_starts.mpr ⟨positive,by omega,by omega,back⟩

#print axioms starts
#print axioms mem_starts
#print axioms starts_count
#print axioms reflect_start
end Erdos478.RobustHalves
