import CunninghamFactorialValuationWindow

/-! Each lifting primitive-root prime contributes a linear term to the
logarithm of the fixed-divisor quotient. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def excess (k p : ℕ) : ℝ := (exponent k p : ℝ) - factorialExponent k p

def liftWeight (p : ℕ) : ℝ := if liftedAt p then 1/((p:ℝ)-1)^2 else 0

theorem excess_nonneg (k : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ excess k p :=
  sub_nonneg.mpr (by exact_mod_cast factorialExponent_le k hp)

theorem excess_approx (k : ℕ) {p : ℕ} (hp : p.Prime) :
    |excess k p - k*liftWeight p| ≤ 2*(Nat.log 2 k + 1:ℕ)+1 := by
  let t : ℝ := (p:ℝ)-1
  have one : 1 ≤ t := by
    dsimp [t]
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have pos : 0<t := lt_of_lt_of_le zero_lt_one one
  let m := k/(p-1)
  let L : ℝ := (Nat.log 2 k+1:ℕ)
  have lp : 0 ≤ L := Nat.cast_nonneg _
  have pk : ((p-1:ℕ):ℝ)=t := by dsimp [t];simp [Nat.cast_sub hp.one_lt.le]
  have mm : (m:ℝ)*t ≤ k := by rw [←pk];exact_mod_cast Nat.div_mul_le_self k (p-1)
  have plus : (k:ℝ)<(m+1)*t := by
    rw [←pk]
    exact_mod_cast (show k<(m+1)*(p-1) by
      have hn : 0<p-1 := by have := hp.one_lt;omega
      exact (Nat.div_lt_iff_lt_mul hn).mp (by exact Nat.lt_succ_self m))
  have low := (le_div_iff₀ pos).mpr mm
  have high := (div_lt_iff₀ pos).mpr plus
  have nonneg : (k.factorial.factorization p : ℝ) ≤ m := by
    exact_mod_cast Nat.factorization_factorial_le_div_pred hp k
  have a := valuation_window hp (show k ≤ k from le_rfl)
  have b := valuation_window hp (Nat.div_le_self k (p-1))
  change (k.factorial.factorization p:ℝ) ≤ k/t ∧ k/t ≤ k.factorial.factorization p+L at a
  change (m.factorial.factorization p:ℝ) ≤ m/t ∧ m/t ≤ m.factorial.factorization p+L at b
  have lift_low : (m:ℝ)/t ≤ (k:ℝ)/t^2 := by
    rw [pow_two,←div_div];exact div_le_div_of_nonneg_right low pos.le
  have lift_high : (k:ℝ)/t^2 ≤ (m:ℝ)/t+1 := by
    rw [pow_two,←div_div,div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne',one_mul]
    linarith
  by_cases h : primitiveAt p
  · have p2 := h.1
    have ord := h.2
    by_cases flat : orderOf (2:ZMod (p^2))=p-1
    · have e : exponent k p=m := by simp [exponent,p2,ord,flat,m]
      have z : liftWeight p=0 := by simp [liftWeight,liftedAt,flat]
      rw [excess,e,factorialExponent,if_pos h,z,mul_zero,sub_zero,abs_le]
      change -(2*L+1) ≤ _ ∧ _ ≤ 2*L+1
      constructor <;> linarith [a.1,a.2]
    · have e : exponent k p=m+m.factorial.factorization p := by simp [exponent,p2,ord,flat,m]
      have w : liftWeight p=1/t^2 := if_pos ⟨h,flat⟩
      rw [excess,e,factorialExponent,if_pos h,w,Nat.cast_add,mul_one_div,abs_le]
      change -(2*L+1) ≤ _ ∧ _ ≤ 2*L+1
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  · have alt : p=2 ∨ orderOf (2:ZMod p)≠p-1 := by
      by_cases pp : p=2
      · exact Or.inl pp
      · exact Or.inr (fun eq => h ⟨pp,eq⟩)
    simp [excess,exponent,alt,factorialExponent,h,liftWeight,liftedAt]
    positivity

#print axioms excess_nonneg
#print axioms excess_approx
end
end CunninghamChain.PairedFixedDivisor
