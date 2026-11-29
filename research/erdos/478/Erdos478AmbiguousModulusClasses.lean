import Erdos478FactorialIndexLossBudget
import Erdos478ModularIndexRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Counting ambiguous classes of factorial indices over every chosen modulus -/
namespace Erdos478.ModularDecoding
open Finset Real
noncomputable section

theorem interval_ambiguous_budget {p b h : ℕ} (hp : p.Prime) (pos : 0<b) (fit : b+h≤p) (hh : 0<h)
    (M : Finset ℕ) :
    (∑ m∈M,(ambiguousClasses (Ico b (b+h)) (fun n => n.factorial%p) m).card) ≤
      5*h*h.sqrt*gapDivisors h :=
  (sum_le_sum (fun _ _ => card_image_le)).trans (interval_tagged_pairs hp pos fit hh M)

theorem uniform_divisor_bound {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℕ,0<h → (gapDivisors h:ℝ)≤C*(h:ℝ)^ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  let k := j+1
  have hk : 0<k := Nat.succ_pos _
  have ke : 1≤ε*k := by
    have gt := (div_lt_iff₀ he).mp hj
    dsimp only [k]
    push_cast
    nlinarith
  let c := divisorFee k^(2^k)
  have hc : 0<c := by unfold c divisorFee;positivity
  refine ⟨c,by exact_mod_cast hc,?_⟩
  intro h hh
  have h₁ : (1:ℝ)≤h := by exact_mod_cast hh
  have ch : (1:ℝ)≤c := by exact_mod_cast hc
  have sub := gapDivisors_power h k hh
  have left : (gapDivisors h:ℝ)^k≤(c:ℝ)*h := by exact_mod_cast sub
  have cpower : (c:ℝ)≤(c:ℝ)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ ch (show 1≤k from hk)
  have hpower : (h:ℝ)≤((h:ℝ)^ε)^k := by
    simpa only [rpow_one,rpow_mul_natCast (Nat.cast_nonneg h)] using (rpow_le_rpow_of_exponent_le h₁ ke)
  apply le_of_not_gt
  intro opposite
  have strict := pow_lt_pow_left₀ opposite (by positivity : 0≤(c:ℝ)*(h:ℝ)^ε) hk.ne'
  rw [mul_pow] at strict
  exact (not_lt_of_ge (left.trans (mul_le_mul cpower hpower (by positivity) (by positivity)))) strict

#print axioms interval_ambiguous_budget
#print axioms uniform_divisor_bound
end
end Erdos478.ModularDecoding
