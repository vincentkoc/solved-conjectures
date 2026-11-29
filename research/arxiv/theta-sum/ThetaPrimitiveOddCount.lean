import ThetaPrimitiveTraceBounds
import ThetaPrimitiveConductorCount

/-! Exact number of primitive odd characters at each odd modulus. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveOddCount
open Finset DirichletCharacter ArithmeticFunction ThetaPrimitiveConductorTrace ThetaPrimitiveMomentLower
open ThetaPrimitiveTraceBounds ThetaPrimitiveConductorCount
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem positive_trace (q : ℕ) [NeZero q] : trace q 1=(prim q:ℂ) := by
  unfold trace
  rw [unit_trace (isCoprime_one_left (x:= (q:ℤ)))]
  simp only [Int.cast_one,ite_true]
  unfold prim
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum]
  apply sum_congr rfl;intro x _
  simp [ArithmeticFunction.intCoe_apply,phi]

theorem negative_trace {q : ℕ} [NeZero q] (ho : Odd q) : trace q (-1)=(μ q:ℂ) := by
  unfold trace
  rw [unit_trace (show IsCoprime (-1:ℤ) q from ⟨-1,0,by ring⟩)]
  classical
  have hq := NeZero.ne q
  have ht : (q,1)∈q.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,hq⟩
  rw [sum_eq_single_of_mem (q,1) ht]
  · simp [show ((-1:ℤ):ZMod 1)=1 from Subsingleton.elim ..]
  · intro x hx hne
    have hd := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have h₁ : x.2≠1 := by
      intro h;apply hne;apply Prod.ext
      · simpa only [h,mul_one] using (Nat.mem_divisorsAntidiagonal.mp hx).1
      · exact h
    have h₂ : ¬x.2∣2 := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h|h
      · exact h₁ h
      · exact ho.not_two_dvd_nat (h ▸ hd)
    have he : ((-1:ℤ):ZMod x.2)≠1 := by
      intro h
      apply h₂
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast at h ⊢
      linear_combination -h
    simp only [if_neg he,mul_zero]

theorem exact_count {q : ℕ} [NeZero q] (ho : Odd q) :
    2*((good q).card:ℝ)=prim q-(μ q:ℤ) := by
  have h := ThetaPrimitiveTraceBounds.parity q 1
  rw [positive_trace,negative_trace ho] at h
  simp only [Int.cast_one,map_one,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

#print axioms positive_trace
#print axioms negative_trace
#print axioms exact_count
end
end Arxiv.«2501.03234».ThetaPrimitiveOddCount
