import Erdos478PolynomialCoordinateHouse
import Mathlib.Algebra.MvPolynomial.Eval

/-! A fixed multivariate polynomial on bounded integer weights has a uniform house bound. -/
namespace Erdos478.ProjectiveErasures
open NumberField
noncomputable section

theorem polynomial_house_bits {K σ : Type*} [Field K] [NumberField K]
    (P : MvPolynomial σ K) : ∃ c : ℕ,∀ (B : ℕ) (u : σ → ℤ),
      (∀ i,(u i).natAbs≤B) → house (MvPolynomial.eval (fun i => (u i : K)) P) ≤ (2:ℝ)^(c*(B+1)) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    obtain ⟨c,hc⟩ := exists_nat_ge (house z)
    refine ⟨c,fun B u _ => ?_⟩
    rw [MvPolynomial.eval_C]
    exact (hc.trans (by exact_mod_cast c.lt_two_pow_self.le : (c:ℝ)≤2^c)).trans <|
      pow_le_pow_right₀ (by norm_num) (by nlinarith only [Nat.zero_le (c*B)])
  | add p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨max c d+1,fun B u small => ?_⟩
    rw [map_add]
    let M := max c d*(B+1)
    have hp' := (hc B u small).trans <| pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (Nat.mul_le_mul_right (B+1) (le_max_left c d))
    have hq' := (hd B u small).trans <| pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (Nat.mul_le_mul_right (B+1) (le_max_right c d))
    apply (house_add_le _ _).trans ((add_le_add hp' hq').trans _)
    change (2:ℝ)^M+2^M≤2^((max c d+1)*(B+1))
    calc
      (2:ℝ)^M+2^M=(2:ℝ)^(M+1) := by rw [pow_succ,mul_two]
      _≤2^((max c d+1)*(B+1)) := pow_le_pow_right₀ (by norm_num) (by dsimp [M];rw [Nat.add_mul,Nat.one_mul];omega)
  | mul_X p i hp =>
    obtain ⟨c,hc⟩ := hp
    refine ⟨c+1,fun B u small => ?_⟩
    rw [map_mul,MvPolynomial.eval_X]
    have h : house (u i:K)≤(2:ℝ)^B := by
      rw [house_intCast,←Int.natCast_natAbs]
      exact_mod_cast (small i).trans B.lt_two_pow_self.le
    apply (house_mul_le _ _).trans <| (mul_le_mul (hc B u small) h (house_nonneg _) (by positivity)).trans _
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by rw [Nat.add_mul,Nat.one_mul];omega)

#print axioms polynomial_house_bits
end
end Erdos478.ProjectiveErasures
