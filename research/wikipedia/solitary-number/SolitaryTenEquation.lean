import FormalConjectures.Wikipedia.SolitaryNumber

/-! Exact abundancy equation for the original friend-of-ten predicate. -/
open Nat Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

private theorem sigma_ten : σ 1 10 = 18 := by
  rw [ArithmeticFunction.sigma_one_apply,show Nat.divisors 10={1,2,5,10} by decide]
  decide

theorem friendly_ten_iff (n : ℕ) : Friendly n 10 ↔ 0 < n ∧ 5 * σ 1 n = 9 * n := by
  simp only [Friendly,sigma_ten]
  omega

theorem friendly_ten_even {n : ℕ} (h : Friendly n 10) (even : Even n) : n = 10 := by
  obtain ⟨hn,eq⟩ := (friendly_ten_iff n).mp h
  have hd : 10 ∣ n := by obtain ⟨u,hu⟩ := even; omega
  obtain ⟨k,rfl⟩ := hd
  by_contra ne
  have hk : 1 < k := by omega
  let S : Finset ℕ := {1,k,2*k,5*k,10*k}
  have sub : S ⊆ (10*k).divisors := by
    intro i hi
    simp only [S,mem_insert,mem_singleton] at hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨10,by ring⟩
    · exact ⟨5,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_rfl
  have sumS : ∑ x ∈ S, x = 1+18*k := by
    simp [S,show 1 ≠ k by omega,
      show 1 ≠ 2*k by omega,show 1 ≠ 5*k by omega,show 1 ≠ 10*k by omega,
      show k ≠ 2*k by omega,show k ≠ 5*k by omega,show k ≠ 10*k by omega,
      show 2*k ≠ 5*k by omega,show 2*k ≠ 10*k by omega,show 5*k ≠ 10*k by omega]
    omega
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) sub (by intros; omega)
  rw [sumS] at le
  rw [ArithmeticFunction.sigma_one_apply] at eq
  omega

#print axioms SolitaryNumber.ClubHeight.friendly_ten_iff
#print axioms SolitaryNumber.ClubHeight.friendly_ten_even
end SolitaryNumber.ClubHeight
