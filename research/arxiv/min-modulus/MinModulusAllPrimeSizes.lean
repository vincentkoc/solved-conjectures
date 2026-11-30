import MinModulusSamplingBounds
import MinModulusAnchorTranslation

/-! # Removing the sampling restriction for every sufficiently large set size -/

open Finset
namespace Arxiv.«2607.08366».RandomValidity

theorem triple_count {n : ℕ} (hn : 9≤n) : n^2 ≤ n.choose 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at ht
    have hm := Nat.mul_le_mul_left n (show 8 ≤ n-1 by omega)
    have incr : 2*n+1 ≤ n.choose 2 := by nlinarith only [hm,ht,hn]
    rw [show (3:ℕ)=2+1 by decide,Nat.choose_succ_succ']
    nlinarith only [ih,incr]

theorem scale_ge_square {n : ℕ} (hn : 9≤n) : n^2 ≤ scale n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have h := Nat.choose_le_middle 3 (2*k+1)
  rw [show (2*k+1)/2=k by omega,←Nat.choose_symm_half k] at h
  unfold scale
  rw [show 2*(k+1)-1=2*k+1 by omega]
  exact (triple_count hn).trans ((Nat.choose_le_choose 3 (by omega : k+1≤2*k+1)).trans h)

private theorem square_le_power {n : ℕ} (hn : 9 ≤ n) : n^2 ≤ 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have he : 2^n=2^(n-1)*2 := by rw [←pow_succ,show n-1+1=n by omega]
    rw [Nat.succ_sub_one,he]
    nlinarith only [ih,Nat.mul_le_mul_left n hn,hn]

theorem sampling_bounds_all {n p : ℕ} [Fact p.Prime] (hn : 9≤n) :
    validFraction n p ≤ 6*p/(scale n:ℝ) ∧
    1-validFraction n p ≤ 2*((scale n:ℝ)-1)/p := by
  classical
  by_cases h : n^2 ≤ p
  · exact sampling_bounds (by omega) h
  have empty : validSets n p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    have hc := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
    let S := SubgroupPacking.shifted A a
    have hS : S.card=n := (SubgroupPacking.shift_card A a).trans hc
    have hz : 0∈S := SubgroupPacking.zero_mem ha
    have inj := SubgroupPacking.anchored_injective (SubgroupPacking.shift_valid (mem_filter.mp hA).2 a) hz
    have low := card_le_univ (image SubgroupPacking.subsetSum (S.erase 0).powerset)
    rw [card_image_of_injOn inj,card_powerset,card_erase_of_mem hz,hS,ZMod.card] at low
    exact h ((square_le_power hn).trans low)
  have B := scale_ge_square hn
  have hs : p+1 ≤ scale n := by omega
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p:ℝ)+1 ≤ scale n := by exact_mod_cast hs
  simp only [validFraction,empty,card_empty,Nat.cast_zero,zero_div,sub_zero]
  exact ⟨by positivity,(le_div_iff₀ pp).mpr (by linarith)⟩

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.triple_count
#print axioms Arxiv.«2607.08366».RandomValidity.scale_ge_square
#print axioms Arxiv.«2607.08366».RandomValidity.sampling_bounds_all
