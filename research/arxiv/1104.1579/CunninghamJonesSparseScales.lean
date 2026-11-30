import CunninghamJonesNormScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sparse clusters of parameter scales containing a dyadic norm root. -/
namespace CunninghamChain.JonesParameterScales
open Finset Filter
open scoped Topology

def suspectIndices (N : ℕ) := (range (N+1)).filter suspect

theorem suspect_count (N : ℕ) : (suspectIndices N).card ≤ 6+5*(N.log2+1) := by
  let S := (suspectIndices N).filter fun k => 6 ≤ k
  have mem {k : ℕ} (h : k ∈ S) : k ≤ N ∧ suspect k ∧ 6 ≤ k := by
    simpa [S,suspectIndices,and_assoc] using h
  let tag := fun k : ℕ => (k.log2,k%5)
  have strict {k l : ℕ} (hk : k ∈ S) (hl : l ∈ S) (lt : k<l) (eq : tag k=tag l) : False := by
    have first : k.log2=l.log2 := congrArg Prod.fst eq
    have last : k%5=l%5 := congrArg Prod.snd eq
    have gap := separated_scales (mem hk).2.2 (mem hk).2.1 (mem hl).2.1 (by omega)
    have up := Nat.lt_log2_self (n:=l)
    have low := Nat.log2_self_le (show k ≠ 0 by have := (mem hk).2.2; omega)
    rw [←first,pow_succ] at up
    omega
  have inj : Set.InjOn tag (S:Set ℕ) := by
    intro k hk l hl eq
    rcases lt_trichotomy k l with h|h|h
    · exact (strict hk hl h eq).elim
    · exact h
    · exact (strict hl hk h eq.symm).elim
  have maps : Set.MapsTo tag (S:Set ℕ) ((range (N.log2+1) ×ˢ range 5 : Finset (ℕ × ℕ)):Set (ℕ × ℕ)) := by
    intro k hk
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    dsimp [tag]; rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (mem hk).1
  have cnt := card_le_card_of_injOn tag maps inj
  simp only [card_product,card_range] at cnt
  have cover : suspectIndices N ⊆ range 6 ∪ S := by
    intro k hk
    by_cases h : k<6
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,by omega⟩)
  have sum := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at sum
  omega

theorem suspect_density_zero :
    Tendsto (fun N : ℕ => ((suspectIndices N).card:ℝ)/N) atTop (𝓝 0) := by
  have logL : Tendsto (fun N : ℕ => Real.logb 2 N / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have oneL : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 0 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ub := (oneL.const_mul 11).add (logL.const_mul 5)
  simp only [mul_zero,add_zero] at ub
  apply squeeze_zero (fun n => by positivity) _ ub
  intro n
  rw [mul_div_assoc',mul_div_assoc',←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have cast := Nat.cast_le (α:=ℝ) |>.mpr (suspect_count n)
  push_cast at cast
  linarith [Real.log2_le_logb n]

#print axioms suspect_count
#print axioms suspect_density_zero
end CunninghamChain.JonesParameterScales
