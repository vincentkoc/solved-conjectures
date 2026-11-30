import CarmichaelTotientPrimeFactorVariance

/-! # Few totients in an interval miss a prescribed prime power -/

open Finset
namespace CarmichaelTotient.LocalMultiplicities

theorem sum_interval (A H : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ interval A H, f n) = ∑ i ∈ range H, f (A+i+1) := by
  apply sum_bij' (fun n _ ↦ n-(A+1)) (fun i _ ↦ A+i+1)
  · intro n hn
    obtain ⟨l,h⟩ := mem_Ioc.mp hn
    exact mem_range.mpr (by omega)
  · intro i hi
    have h := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro n hn
    obtain ⟨l,h⟩ := mem_Ioc.mp hn
    omega
  · intro i hi
    omega
  · intro n hn
    obtain ⟨l,h⟩ := mem_Ioc.mp hn
    congr 1 <;> omega

theorem prime_power_exceptions (A H p v : ℕ) (S : Finset ℕ)
    (pr : ∀ q ∈ S, q.Prime) (cl : ∀ q ∈ S, p ∣ q-1) (cut : (v:ℝ) ≤ mass S/2) :
    ((((interval A H).filter (fun n ↦ ¬p^v ∣ n.totient)).card:ℝ)*(mass S/2)^2) ≤
      H*mass S+3*(S.card:ℝ)^2 := by
  classical
  let E := (interval A H).filter (fun n ↦ ¬p^v ∣ n.totient)
  let f (n : ℕ) := (((hits S n).card:ℝ)-mass S)^2
  have point (n : ℕ) (hn : n ∈ E) : (mass S/2)^2 ≤ f n := by
    obtain ⟨mem,missing⟩ := mem_filter.mp hn
    have np : n ≠ 0 := by
      have low := (mem_Ioc.mp mem).1
      omega
    have small : (hits S n).card < v := by
      by_contra! big
      exact missing ((pow_dvd_pow p big).trans (hit_power_dvd np S pr cl))
    have bound : ((hits S n).card:ℝ) ≤ v := by exact_mod_cast small.le
    have mn : 0 ≤ mass S := by unfold mass; positivity
    change _ ≤ (((hits S n).card:ℝ)-mass S)^2
    calc
      _ ≤ (mass S-((hits S n).card:ℝ))^2 := by gcongr <;> linarith
      _ = _ := by ring
  have total := (sum_le_sum (s:=E) point).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ ↦ sq_nonneg _))
  have b := variance A H S pr
  rw [←sum_interval A H (fun n ↦ (((hits S n).card:ℝ)-mass S)^2)] at b
  exact (by simpa only [sum_const,nsmul_eq_mul] using total.trans b)

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.sum_interval
#print axioms CarmichaelTotient.LocalMultiplicities.prime_power_exceptions
