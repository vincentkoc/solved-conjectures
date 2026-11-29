import CunninghamFactorialLocalError

/-! Above the square root, the excess can only come from advancing
the integer-part denominator from a prime to its predecessor. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def floorGap (k p : ℕ) : ℝ :=
  ((k/(p-1):ℕ):ℝ) - ((k/p:ℕ):ℝ)

theorem floorGap_nonneg (k : ℕ) {p : ℕ} (hp : 1<p) : 0 ≤ floorGap k p := by
  apply sub_nonneg.mpr
  exact_mod_cast Nat.div_le_div_left (show p-1 ≤ p by omega) (show 0<p-1 by omega)

private theorem single_factorial {p k : ℕ} (hp : p.Prime) (hk : k<p^2) :
    k.factorial.factorization p=k/p := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · simp
  rw [Nat.factorization_factorial hp ((Nat.log_lt_iff_lt_pow hp.one_lt pos.ne').mpr hk)]
  simp [show Ico 1 2 = {1} by decide]

theorem excess_le_gap {k p : ℕ} (hp : p.Prime) (large : k<(p-1)^2) :
    excess k p ≤ floorGap k p := by
  have pos : 0<p-1 := by have := hp.one_lt;omega
  have pp : p-1 ≤ p := Nat.sub_le _ _
  have sq : k<p^2 := large.trans_le (Nat.pow_le_pow_left pp _)
  have small : k/(p-1)<p-1 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [pow_two] using large)
  have zero : (k/(p-1)).factorial.factorization p=0 :=
    Nat.eq_zero_of_le_zero ((Nat.factorization_factorial_le_div_pred hp _).trans
      (Nat.div_eq_of_lt small).le)
  by_cases h : primitiveAt p
  · simp only [excess,factorialExponent,if_pos h,single_factorial hp sq,floorGap,exponent,
      h.1,h.2,ne_eq,not_true_eq_false,or_self,if_false,zero,Nat.add_zero,ite_self,le_refl]
  · have alt : p=2 ∨ orderOf (2:ZMod p)≠p-1 := by
      by_cases eq : p=2
      · exact Or.inl eq
      · exact Or.inr fun o => h ⟨eq,o⟩
    simpa [excess,exponent,alt,factorialExponent,h] using floorGap_nonneg k hp.one_lt

theorem floorGap_sum (k r b : ℕ) (rb : r ≤ b) :
    ∑ p ∈ Ioc r b, floorGap k p = ((k/r:ℕ):ℝ)-((k/b:ℕ):ℝ) := by
  induction b, rb using Nat.le_induction with
  | base => simp
  | succ b rb ih =>
    rw [sum_Ioc_succ_top rb,ih,floorGap]
    simp only [Nat.add_sub_cancel]
    ring

#print axioms excess_le_gap
#print axioms floorGap_sum
end
end CunninghamChain.PairedFixedDivisor
