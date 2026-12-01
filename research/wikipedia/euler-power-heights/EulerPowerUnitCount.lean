import EulerPowerPrimeDescent
import Mathlib.Algebra.BigOperators.ModEq

/-! Exact counts from a modular zero-or-one test for every summand. -/

set_option pp.fullNames true

open Finset

namespace EulerSumOfPowers.Height

theorem unit_count {p M n k b : ℕ} (a : Fin n → ℕ) (hn : n < M) (hm : 1 < M)
    (indicator : ∀ x : ℕ, x^k ≡ (if p ∣ x then 0 else 1) [MOD M])
    (sum : ∑ i, (a i)^k=b^k) :
    (univ.filter (fun i => ¬p ∣ a i)).card = if p ∣ b then 0 else 1 := by
  classical
  have e := Nat.ModEq.sum (s:=univ) (fun i _ => indicator (a i))
  rw [sum] at e
  have eqn := e.symm.trans (indicator b)
  have c : (∑ i : Fin n, if p ∣ a i then 0 else 1) =
      (univ.filter (fun i => ¬p ∣ a i)).card := by
    calc
      _ = ∑ i : Fin n, if ¬ p ∣ a i then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : p ∣ a i <;> simp [h]
      _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]
  rw [c] at eqn
  have bound : (univ.filter (fun i => ¬p ∣ a i)).card ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun i => ¬p ∣ a i)
  change _ % _ = _ % _ at eqn
  rwa [Nat.mod_eq_of_lt (bound.trans_lt hn),Nat.mod_eq_of_lt (by split <;> omega)] at eqn

/-- Normalizing away a common factor of p leaves one exceptional term whose kth power
agrees with the right-hand side modulo p^k. -/
theorem normalized_exception {p M n k b : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : 1 < n)
    (small : n < M) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (sum : ∑ i, (a i)^k=b^k)
    (indicator : ∀ x : ℕ, x^k ≡ (if p ∣ x then 0 else 1) [MOD M]) :
    ∃ u v : ℕ, 0<u ∧ u<v ∧ v≤b ∧ ¬p ∣ u ∧ ¬p ∣ v ∧ p^k ∣ v^k-u^k := by
  classical
  have hb := (ha ⟨0,by omega⟩).trans (term_lt_base hn a ha sum ⟨0,by omega⟩)
  obtain ⟨c,v,_,le,good,eqn,i,hi⟩ := prime_descent p hp n k hk b hb a ha sum
  have cnt := unit_count c small (by omega) indicator eqn
  have nonempty : (univ.filter (fun j => ¬p ∣ c j)).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have cop : ¬p ∣ v := by
    intro dv
    rw [if_pos dv] at cnt
    exact (card_pos.mpr nonempty).ne' cnt
  rw [if_neg cop] at cnt
  obtain ⟨j,hj,missing⟩ := isolated_term c eqn cnt
  exact ⟨c j,v,good j,term_lt_base hn c good eqn j,le,hj,cop,missing⟩

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.unit_count
#print axioms EulerSumOfPowers.Height.normalized_exception
