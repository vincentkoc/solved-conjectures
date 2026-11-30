import Green21ExactDyadicOrder
import Mathlib.Algebra.Order.Ring.Abs

/-! # A greedy bound on cancellation among dyadic coefficients -/

namespace Green21DyadicPartialSums

open Finset Green21ExactDyadicOrder

theorem power_le_abs {z : ℤ} (hz : z≠0) : (2:ℤ)^(ord z) ≤ |z| :=
  Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr (exact_order hz).1)

theorem at_rest {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (I J : Finset ι) (hJ : J⊆I)
    (hn : (∑ j∈J,a j)≠0)
    (stop : ∀ i∈I,i∉J → ord (∑ j∈J,a j)<ord (a i)) :
    ord (∑ i∈I,a i)=ord (∑ j∈J,a j) := by
  apply (transfer hn _).2
  rw [←sum_sdiff hJ,add_sub_cancel_right]
  apply dvd_sum
  intro i hi
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
  exact divides.mpr (Or.inr (stop i hin hout))

theorem growth {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (I : Finset ι) (B : ℕ)
    (safe : ∀ J⊆I, J.Nonempty → (∑ i∈J,a i)≠0)
    (bound : ∀ i∈I, |a i| ≤ B*(2:ℤ)^(ord (a i))) (m : ℕ) :
    ∀ J⊆I, J.Nonempty → I.card≤J.card+m →
    (2:ℤ)^(ord (∑ i∈I,a i)) ≤ |∑ j∈J,a j| * ((B:ℤ)+1)^m := by
  induction m with
  | zero =>
    intro J hJ ne sz
    have eq : J=I := eq_of_subset_of_card_le hJ (by omega)
    subst J
    simpa using power_le_abs (safe I (Subset.rfl) ne)
  | succ m ih =>
    intro J hJ ne sz
    by_cases stop : ∀ i∈I,i∉J → ord (∑ j∈J,a j)<ord (a i)
    · rw [at_rest a I J hJ (safe J hJ ne) stop]
      have one : (1:ℤ)≤((B:ℤ)+1)^(m+1) := one_le_pow₀ (by omega)
      exact (power_le_abs (safe J hJ ne)).trans (le_mul_of_one_le_right (abs_nonneg _) one)
    · push Not at stop
      obtain ⟨i,hi,notin,lev⟩ := stop
      have subset : insert i J ⊆ I := insert_subset hi hJ
      have sz' : I.card≤(insert i J).card+m := by rw [card_insert_of_notMem notin]; omega
      have p := ih (insert i J) subset (insert_nonempty ..) sz'
      rw [sum_insert notin] at p
      have term : |a i| ≤ (B:ℤ)*|∑ j∈J,a j| :=
        (bound i hi).trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) lev).trans (power_le_abs (safe J hJ ne)))
          (by positivity))
      have step : |a i+∑ j∈J,a j| ≤ |∑ j∈J,a j| * ((B:ℤ)+1) := by
        have tri := abs_add_le (a i) (∑ j∈J,a j)
        linarith
      calc
        _ ≤ _ := p
        _ ≤ (|∑ j∈J,a j| * ((B:ℤ)+1))*((B:ℤ)+1)^m :=
          mul_le_mul_of_nonneg_right step (by positivity)
        _ = _ := by ring

end Green21DyadicPartialSums

#print axioms Green21DyadicPartialSums.growth
