import TauFinitePrimeDensities

/-! # Uniform comparison between finite sets of prime restrictions -/

open Finset
namespace RamanujanTau.ZeroDensity

lemma good_anti {P Q : Set ℕ} (h : P ⊆ Q) (N : ℕ) :
    goodSet Q N ⊆ goodSet P N := by
  intro n hn
  obtain ⟨hn,hN,hQ⟩ := mem_goodSet.mp hn
  exact mem_goodSet.mpr ⟨hn,hN,fun p hp => hQ p (h hp)⟩

lemma good_add_primes (S U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p) (N : ℕ) :
    ((goodSet (↑S) N).card:ℝ) ≤ ((goodSet (↑(S∪U)) N).card:ℝ) +
        N * ∑ p ∈ U, (1/(p:ℝ)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    have hpr := hU p (mem_insert_self _ _)
    have old := ih (fun q hq => hU q (mem_insert_of_mem hq))
    have hstep : ((goodSet (↑(S∪U)) N).card:ℝ) ≤
        ((goodSet (↑(insert p (S∪U))) N).card:ℝ) + (N:ℝ)/p := by
      by_cases hm : p ∈ S∪U
      · rw [insert_eq_of_mem hm]
        exact le_add_of_nonneg_right (by positivity)
      · have eq := good_count_insert hpr (show p ∉ (↑(S∪U) : Set ℕ) from hm) N
        rw [eq,Finset.coe_insert,Nat.cast_add]
        apply add_le_add_right
        exact (Nat.cast_le.mpr (good_le _ _)).trans Nat.cast_div_le
    rw [union_insert, sum_insert hp, mul_add]
    linarith [show (N:ℝ)*(1/(p:ℝ)) = N/p by ring]

lemma mass_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 0 < mass S := by
  apply prod_pos
  intro p hp
  exact div_pos (by exact_mod_cast (hS p hp).pos) (by positivity)

lemma one_add_tail_le (U : Finset ℕ) :
    1 + (∑ p ∈ U, (1 / (p:ℝ))) ≤ ∏ p ∈ U, (1 + 1/(p:ℝ)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have h1 : 0 ≤ ∑ q ∈ U, (1/(q:ℝ)) := by positivity
    have h2 : 0 ≤ 1/(p:ℝ) := by positivity
    nlinarith [mul_nonneg h1 h2, mul_le_mul_of_nonneg_left ih h2]

lemma inverse_mass {U : Finset ℕ} (hU : ∀ p ∈ U, Nat.Prime p) :
    (∏ p ∈ U, (1 + 1/(p:ℝ))) * mass U = 1 := by
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h : (0:ℝ) < p := by exact_mod_cast (hU p hp).pos
  unfold factor
  field_simp

/-- Discarding the primes in T∖S costs at most mass(S)/mass(T) − 1 in the
normalized count, uniformly in the cutoff. -/
theorem finite_loss {S T : Finset ℕ} (hsub : S ⊆ T) (hT : ∀ p ∈ T, Nat.Prime p)
    (N : ℕ) (hN : 0 < N) :
    ((goodSet (↑S) N).card:ℝ)/N ≤ ((goodSet (↑T) N).card:ℝ)/N + mass S / mass T - 1 := by
  classical
  let U := T \ S
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp => hT p (mem_sdiff.mp hp).1
  have hjoin : S∪U = T := by dsimp [U]; exact union_sdiff_of_subset hsub
  have hprod : mass U * mass S = mass T := prod_sdiff hsub
  have hp := inverse_mass hU
  have ident : (∏ p ∈ U, (1 + 1/(p:ℝ))) = mass S / mass T := by
    apply (eq_div_iff (mass_pos hT).ne').mpr
    rw [← hprod, ← mul_assoc,hp,one_mul]
  have hsum := one_add_tail_le U
  rw [ident] at hsum
  have hcount := good_add_primes S U hU N
  rw [hjoin] at hcount
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd := (div_le_div_iff_of_pos_right hpos).mpr hcount
  rw [add_div,mul_div_cancel_left₀ _ hpos.ne'] at hd
  linarith

#print axioms RamanujanTau.ZeroDensity.good_anti
#print axioms RamanujanTau.ZeroDensity.good_add_primes
#print axioms RamanujanTau.ZeroDensity.mass_pos
#print axioms RamanujanTau.ZeroDensity.one_add_tail_le
#print axioms RamanujanTau.ZeroDensity.inverse_mass
#print axioms RamanujanTau.ZeroDensity.finite_loss
end RamanujanTau.ZeroDensity
