import ThetaEndpointNestedProgression
import ThetaEndpointTrimmedExamples
import ThetaPrimeProgressions

/-! Positive original theta values coexist with large retained waves on every prescribed endpoint scale. -/
namespace Arxiv.«2501.03234».ThetaPositiveWaveProgressions
open Finset Filter Real ThetaEndpointNestedProgression ThetaEndpointPrimeWindow ThetaSquarefreeEndpoint
open ThetaEndpointTrimmedExamples ThetaPrimeProgressions
noncomputable section

def pattern (a₀ b p : ℕ) : Prop := p%8=1 ∧ (length b)^2 < p ∧ ∀ a∈Icc a₀ b,survives a p

theorem alignment : ∃ a₀ : ℕ,∀ b≥a₀,∀ p : ℕ,p.Prime → p ≡ 1 [MOD common b] → pattern a₀ b p := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp all_primes
  refine ⟨J,fun b hb p hp hc => ?_⟩
  have h (a : ℕ) (ha : J ≤ a) (hab : a ≤ b) := hJ a ha p hp (Nat.ModEq.of_dvd (all_dvd hab) hc)
  exact ⟨(h b hb le_rfl).1,(h b hb le_rfl).2.1,fun a ha => (h a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2).2.2⟩

theorem reciprocal_mass : ∃ a₀ : ℕ,∀ b≥a₀,∀ ε : ℝ,0<ε →
    ¬Summable (primeRecip (fun p => pattern a₀ b p ∧ (p:ℝ)*log p/4<(S p:ℝ) ∧
      |(S p:ℝ)/((p:ℝ)*log p)-1/2|<ε)) := by
  classical
  obtain ⟨J,hJ⟩ := alignment
  refine ⟨J,fun b hb ε hε => ?_⟩
  let m := common b
  let : NeZero m := ⟨(common_pos b).ne'⟩
  let δ := min ε (1/4)
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hg := nonsummable_good_class (q:=m) (a:=1) isUnit_one hδ
  intro h
  apply hg
  apply Summable.of_nonneg_of_le _ _ h
  · intro p;unfold primeRecip;split <;> positivity
  · intro p
    unfold primeRecip
    split
    next H =>
      obtain ⟨hp,hpclass,hgood⟩ := H
      have hclass : p ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff p 1 m).mp (by simpa only [Nat.cast_one] using hpclass)
      have hpat := hJ b hb p hp hclass
      have hpl : 0<(p:ℝ)*log p := mul_pos (by exact_mod_cast hp.pos) (log_pos (by exact_mod_cast hp.one_lt))
      have hlo := (abs_lt.mp hgood).1
      have hratio : 1/4<(S p:ℝ)/((p:ℝ)*log p) := by linarith only [hlo,(min_le_right ε (1/4:ℝ))]
      have hS : (p:ℝ)*log p/4<(S p:ℝ) := by linarith only [(lt_div_iff₀ hpl).mp hratio]
      rw [if_pos ⟨hp,hpat,hS,hgood.trans_le (min_le_left ..)⟩]
    next => split <;> positivity

#print axioms alignment
#print axioms reciprocal_mass
end
end Arxiv.«2501.03234».ThetaPositiveWaveProgressions
