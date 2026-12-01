import SolitaryEulerClearing

/-! Integer rounding for a pair of Euler products with a small discrepancy. -/
open Finset
namespace SolitaryNumber.ClubHeight

private theorem small_loss (S : Finset ℕ) (a t : ℕ) (ht : 0 < t)
    (large : 2*a*S.card < t) (lo : ∀ p ∈ S, t ≤ p) :
    0 ≤ (a : ℚ)*(1-tailProduct S) ∧ (a : ℚ)*(1-tailProduct S) < 1/2 := by
  have h := tail_bounds S t ht lo
  have tr : 0 < (t : ℚ) := by exact_mod_cast ht
  have tight : 2*(a : ℚ)*(S.card : ℚ) < t := by exact_mod_cast large
  refine ⟨mul_nonneg (by positivity) (by linarith [h.2.1]),?_⟩
  apply (mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ (a : ℚ) by positivity)).trans_lt
  rw [← mul_div_assoc,div_lt_iff₀ tr]
  linarith

theorem round_tail (L R : Finset ℕ) (a b t : ℕ) (ht : 0 < t)
    (tl : 2*a*L.card < t) (tr : 2*b*R.card < t)
    (hl : ∀ p ∈ L,t ≤ p) (hr : ∀ p ∈ R,t ≤ p)
    (close : |(a : ℚ)*tailProduct L-(b : ℚ)*tailProduct R| < 1/2) : a=b := by
  have ll := small_loss L a t ht tl hl
  have rr := small_loss R b t ht tr hr
  obtain ⟨neg,pos⟩ := abs_lt.mp close
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have g : (a : ℚ)+1 ≤ b := by exact_mod_cast h
    nlinarith only [g,neg,ll.1,rr.2]
  · have g : (b : ℚ)+1 ≤ a := by exact_mod_cast h
    nlinarith only [g,pos,rr.1,ll.2]

theorem scaled_discrepancy (S L R : Finset ℕ) (A B : ℕ) (pos : ∀ q ∈ S, 0 < q) :
    ((A*scale S L : ℕ) : ℚ)*tailProduct (L\S)-((B*scale S R : ℕ) : ℚ)*tailProduct (R\S)=
      (∏ v ∈ S,(v : ℚ))*((A : ℚ)*tailProduct L-(B : ℚ)*tailProduct R) := by
  rw [Nat.cast_mul,Nat.cast_mul,scale_eq S L pos,scale_eq S R pos]
  nth_rw 1 [split_tail S L]
  nth_rw 1 [split_tail S R]
  ring

#print axioms SolitaryNumber.ClubHeight.round_tail
#print axioms SolitaryNumber.ClubHeight.scaled_discrepancy
end SolitaryNumber.ClubHeight
