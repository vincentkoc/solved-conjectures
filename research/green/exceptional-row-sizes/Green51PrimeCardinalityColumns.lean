import Green51LargeExceptionalFactors
import Mathlib.NumberTheory.PrimeCounting

/-! # Seven disjoint columns of exceptional cardinalities -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset
open scoped Classical

noncomputable def exceptionSet (X : ℕ) := (Icc 1 X).filter Exceptional

def primeColumn (X s : ℕ) := (((X/s).primesLE).filter fun p => 9<p).image (s*·)

def mainColumns (X : ℕ) := small.biUnion (primeColumn X)

theorem small_range {s : ℕ} (hs : s∈small) : 0<s ∧ s≤9 := by
  simp [small] at hs; omega

theorem columns_disjoint (X : ℕ) : (small : Set ℕ).PairwiseDisjoint (primeColumn X) := by
  intro s hs t ht hst
  apply disjoint_left.mpr
  intro z hz hzt
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨q,hq,h⟩ := mem_image.mp hzt
  obtain ⟨hp,hp9⟩ := mem_filter.mp hp
  obtain ⟨hq,hq9⟩ := mem_filter.mp hq
  have pp := (Nat.mem_primesLE.mp hp).2
  have qp := (Nat.mem_primesLE.mp hq).2
  have pd : p∣t*q := h ▸ dvd_mul_left ..
  have eq : q=p := (qp.dvd_iff_eq pp.ne_one).mp (pp.dvd_mul.mp pd |>.resolve_left (fun v =>
    (not_le_of_gt hp9) (le_trans (Nat.le_of_dvd (small_range ht).1 v) (small_range ht).2)))
  rw [eq] at h
  exact hst (Nat.mul_right_cancel pp.pos h.symm)

theorem column_lower (X : ℕ) {s : ℕ} (hs : s∈small) :
    (X/s).primeCounting≤(primeColumn X s).card+9 := by
  have inj : Function.Injective (s*·) := fun _ _ e => Nat.mul_left_cancel (small_range hs).1 e
  rw [primeColumn, card_image_of_injective _ inj,←Nat.primesLE_card_eq_primeCounting]
  have bound : (((X/s).primesLE).filter fun p => ¬9<p)⊆Icc 1 9 := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,by omega⟩
  have cards := card_le_card bound
  rw [Nat.card_Icc] at cards
  have split := card_filter_add_card_filter_not (s:=(X/s).primesLE) (fun p => 9<p)
  omega

theorem main_lower (X : ℕ) :
    ∑ s∈small, (X/s).primeCounting ≤ (exceptionSet X).card+63 := by
  have inc : mainColumns X ⊆ exceptionSet X := by
    intro z hz
    obtain ⟨s,hs,hz⟩ := mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,_⟩ := mem_filter.mp hp
    obtain ⟨lim,pp⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (small_range hs).1 pp.pos,
      mul_comm p s ▸ (Nat.le_div_iff_mul_le (small_range hs).1).mp lim⟩,prime_times_small pp hs⟩
  have total := sum_le_sum (s:=small) (fun s hs => column_lower X hs)
  rw [sum_add_distrib,←card_biUnion (columns_disjoint X)] at total
  simp only [sum_const,card_small,nsmul_eq_mul] at total
  have final := card_le_card inc
  change (small.biUnion (primeColumn X)).card≤_ at final
  omega

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.exceptionSet
#print axioms Green51RootSizeSieve.primeColumn
#print axioms Green51RootSizeSieve.mainColumns
#print axioms Green51RootSizeSieve.small_range
#print axioms Green51RootSizeSieve.columns_disjoint
#print axioms Green51RootSizeSieve.column_lower
#print axioms Green51RootSizeSieve.main_lower
