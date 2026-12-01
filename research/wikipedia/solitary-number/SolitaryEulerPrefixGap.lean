import Mathlib

/-! A rational separation bound for two products of Euler factors with large denominators. -/
open Finset
namespace SolitaryNumber.ClubHeight

def tailProduct (s : Finset ℕ) : ℚ := ∏ q ∈ s, (1 - (q : ℚ)⁻¹)

theorem tail_bounds (s : Finset ℕ) (t : ℕ) (ht : 0 < t) (lower : ∀ q ∈ s, t ≤ q) :
    0 ≤ tailProduct s ∧ tailProduct s ≤ 1 ∧
      1 - tailProduct s ≤ (s.card : ℚ) / t := by
  induction s using Finset.induction_on with
  | empty => simp [tailProduct]
  | @insert q s hq ih =>
    have hqt := lower q (mem_insert_self q s)
    have htr : 0 < (t : ℚ) := by exact_mod_cast ht
    have hqr : (t : ℚ) ≤ q := by exact_mod_cast hqt
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have inv1 : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have invt : (q : ℚ)⁻¹ ≤ (t : ℚ)⁻¹ := inv_anti₀ htr hqr
    obtain ⟨nonneg,le,loss⟩ := ih (fun i hi => lower i (mem_insert_of_mem hi))
    rw [show tailProduct (insert q s) = (1-(q : ℚ)⁻¹)*tailProduct s by
      simp [tailProduct,hq],card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one]
    have h0 : 0 ≤ (q : ℚ)⁻¹ := inv_nonneg.mpr (by positivity)
    have hstep := mul_le_mul_of_nonneg_left le h0
    refine ⟨mul_nonneg (by linarith) nonneg,?_,?_⟩
    · nlinarith only [le,mul_nonneg h0 nonneg]
    · rw [add_div,one_div]
      nlinarith only [loss,hstep,invt]

private theorem one_side (a b t : ℕ) (L R : Finset ℕ) (ht : 0 < t) (lt : b < a)
    (hl : ∀ q ∈ L, t ≤ q) (hr : ∀ q ∈ R, t ≤ q)
    (join : (a : ℚ)*tailProduct L = (b : ℚ)*tailProduct R) : t ≤ a*L.card := by
  have lb := (tail_bounds L t ht hl).2.2
  have rb := (tail_bounds R t ht hr).2.1
  have gap : (b : ℚ)+1 ≤ a := by exact_mod_cast lt
  have h0 : (0 : ℚ) ≤ a := by positivity
  have h1 : (0 : ℚ) ≤ b := by positivity
  have bound : (1 : ℚ) ≤ (a : ℚ)*((L.card : ℚ)/t) := by
    nlinarith only [gap,join,mul_le_mul_of_nonneg_left lb h0,mul_le_mul_of_nonneg_left rb h1]
  rw [← mul_div_assoc] at bound
  have htr : 0 < (t : ℚ) := by exact_mod_cast ht
  have v := (le_div_iff₀ htr).mp bound
  rw [one_mul] at v
  exact_mod_cast v

theorem next_factor_le (a b t : ℕ) (L R : Finset ℕ) (ht : 0 < t) (ne : a ≠ b)
    (hl : ∀ q ∈ L, t ≤ q) (hr : ∀ q ∈ R, t ≤ q)
    (join : (a : ℚ)*tailProduct L = (b : ℚ)*tailProduct R) :
    t ≤ max (a*L.card) (b*R.card) := by
  rcases lt_or_gt_of_ne ne with hab|hab
  · exact (one_side b a t R L ht hab hr hl join.symm).trans (le_max_right ..)
  · exact (one_side a b t L R ht hab hl hr join).trans (le_max_left ..)

#print axioms SolitaryNumber.ClubHeight.tail_bounds
#print axioms SolitaryNumber.ClubHeight.next_factor_le
end SolitaryNumber.ClubHeight
