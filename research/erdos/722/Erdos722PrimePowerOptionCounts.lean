import Erdos722UnassignedSublineCoordinates

/-! Prime-power option counts are differences of successive subfield orders. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem prime_power_option_count (A : Set K) {p : ℕ} (hp : p.Prime) (j : ℕ)
    (dv : p^(j+1)∣Module.finrank (Subfield.closure A) K) :
    (unusedOfDegree A (p^(j+1))).card=
      (Nat.card (Subfield.closure A))^(p^(j+1))-(Nat.card (Subfield.closure A))^(p^j) := by
  let layer (i : ℕ) := univ.filter fun x : K ↦ nextDegree A x∣p^i
  have inc : p^j∣p^(j+1) := pow_dvd_pow _ (Nat.le_succ _)
  have le : layer j⊆layer (j+1) := fun x hx ↦ mem_filter.mpr ⟨mem_univ x,dvd_trans (mem_filter.mp hx).2 inc⟩
  have new : (univ.filter fun x : K ↦ nextDegree A x=p^(j+1))=layer (j+1) \ layer j := by
    ext x
    simp only [layer,mem_filter,mem_univ,true_and,mem_sdiff]
    constructor
    · rintro eq
      rw [eq]
      exact ⟨dvd_rfl,fun bad ↦ (Nat.not_succ_le_self j) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp bad)⟩
    · rintro ⟨yes,no⟩
      obtain ⟨k,kle,hk⟩ := (Nat.dvd_prime_pow hp).mp yes
      have gt : ¬k≤j := fun lo ↦ no (hk ▸ pow_dvd_pow p lo)
      rwa [show k=j+1 by omega] at hk
  have ne : p^(j+1)≠1 := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)).ne'
  rw [unassigned_nontrivial A ne,new,card_sdiff_of_subset le]
  exact congrArg₂ Nat.sub (next_degree_cumulative A dv) (next_degree_cumulative A (dvd_trans inc dv))

#print axioms prime_power_option_count
end Erdos722.SublineInterpolation
