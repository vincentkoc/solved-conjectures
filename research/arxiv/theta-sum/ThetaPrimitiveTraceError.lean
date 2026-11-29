import ThetaPrimitiveTraceBounds
import ThetaPrimitiveHarmonicClasses

/-! Uniform cancellation of all noninitial harmonic terms after averaging over primitive odd characters. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveTraceError
open Finset Complex DirichletCharacter ThetaPrimitiveTraceBounds ThetaPrimitiveMomentLower
noncomputable section

private theorem plus_iff {d n : ℕ} (hn : 1≤n) : (n:ZMod d)=1 ↔ d∣n-1 := by
  rw [←Nat.cast_one (R:=ZMod d)]
  rw [ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => (Nat.modEq_iff_dvd' hn).mp h.symm,fun h => ((Nat.modEq_iff_dvd' hn).mpr h).symm⟩

private theorem minus_iff (d n : ℕ) : -(n:ZMod d)=1 ↔ d∣n+1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linear_combination -h

theorem per_divisor {d : ℕ} (hd : 0<d) (K : ℕ) :
    ∑ n∈Ico 2 K,(weight d (n:ℤ)+weight d (-(n:ℤ)))*(n:ℝ)⁻¹≤4*(harmonic K:ℝ) := by
  have h (n : ℕ) (hn : n∈Ico 2 K) :
      (weight d (n:ℤ)+weight d (-(n:ℤ)))*(n:ℝ)⁻¹=
      (d.totient:ℝ)*((if d∣n-1 then (n:ℝ)⁻¹ else 0)+(if d∣n+1 then (n:ℝ)⁻¹ else 0)) := by
    unfold weight;simp only [Int.cast_neg,Int.cast_natCast,plus_iff (show 1≤n by have := mem_Ico.mp hn;omega),minus_iff]
    split_ifs <;> ring
  rw [sum_congr rfl h,←mul_sum,sum_add_distrib,←sum_filter,←sum_filter]
  have hc := add_le_add (ThetaPrimitiveHarmonicClasses.plus hd (K:=K)) (ThetaPrimitiveHarmonicClasses.minus hd (K:=K))
  have hH : 0≤(harmonic K:ℝ) := by unfold harmonic;positivity
  apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans
  have he : 2*(harmonic K:ℝ)/d+2*(harmonic K:ℝ)/d=4*(harmonic K:ℝ)/d := by ring
  rw [he,←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd)]
  nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d) : (d.totient:ℝ)≤d) hH]

theorem tail (q : ℕ) [NeZero q] (K : ℕ) :
    ‖∑ n∈Ico 2 K,(2*∑ χ∈good q,χ (n:ZMod q))/(n:ℂ)‖≤4*(harmonic K:ℝ)*q.divisors.card := by
  classical
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ n∈Ico 2 K,∑ x∈q.divisorsAntidiagonal,(weight x.2 (n:ℤ)+weight x.2 (-(n:ℤ)))*(n:ℝ)⁻¹ := by
         apply sum_le_sum;intro n _
         rw [norm_div,Complex.norm_natCast,div_eq_mul_inv,←sum_mul]
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         simpa only [Int.cast_natCast] using odd_bound q (n:ℤ)
       _ = ∑ x∈q.divisorsAntidiagonal,∑ n∈Ico 2 K,(weight x.2 (n:ℤ)+weight x.2 (-(n:ℤ)))*(n:ℝ)⁻¹ := sum_comm
       _ ≤ ∑ _x∈q.divisorsAntidiagonal,4*(harmonic K:ℝ) := by
         apply sum_le_sum;intro x hx
         exact per_divisor (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)) K
       _ = _ := by
         rw [Nat.sum_divisorsAntidiagonal (fun _ _ => 4*(harmonic K:ℝ))]
         simp [mul_comm]

#print axioms per_divisor
#print axioms tail
end
end Arxiv.«2501.03234».ThetaPrimitiveTraceError
