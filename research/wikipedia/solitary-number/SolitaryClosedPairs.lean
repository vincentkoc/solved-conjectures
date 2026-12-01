import SolitaryEulerClearing

/-! A completed proper collection of prime-power pairs gives strictly smaller abundancy. -/
open Finset
namespace SolitaryNumber.ClubHeight

theorem positive_tail {U : Finset ℕ} (h : ∀ p ∈ U, 1 < p) : 0 < tailProduct U := by
  apply Finset.prod_pos
  intro p hp
  have one : (1 : ℚ) < p := by exact_mod_cast h p hp
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ one)

theorem closed_pair_ne {A B : ℕ} {U L : Finset ℕ} {q : ℕ → ℕ}
    (sub : U ⊂ L) (ha : 0 < A) (base : ∀ p ∈ L, 1 < p)
    (larger : ∀ p ∈ L, p < q p) (inj : Set.InjOn q L)
    (join : (A : ℚ)*tailProduct L=(B : ℚ)*tailProduct (L.image q)) :
    (A : ℚ)*tailProduct U ≠ (B : ℚ)*tailProduct (U.image q) := by
  let W := L\U
  have hW : W.Nonempty := sdiff_nonempty_of_card_lt_card (card_lt_card sub)
  have hu : 0 < (A : ℚ)*tailProduct U := mul_pos (by positivity) (positive_tail (fun p hp => base p (sub.1 hp)))
  have parts (K : Finset ℕ) (f : ℕ → ℚ) (h : K ⊆ L) :
      (∏ x ∈ L, f x)=(∏ x ∈ K, f x)*(∏ x ∈ L\K, f x) := by rw [mul_comm,prod_sdiff h]
  have combine : tailProduct L=tailProduct U*tailProduct W := parts U _ sub.1
  have flat (K : Finset ℕ) (h : K ⊆ L) :
      tailProduct (K.image q)=∏ p ∈ K, (1-(q p : ℚ)⁻¹) := by
    unfold tailProduct
    exact prod_image (fun a ha b hb eq => inj (h ha) (h hb) eq)
  have combineQ : tailProduct (L.image q)=tailProduct (U.image q)*tailProduct (W.image q) := by
    rw [flat L Subset.rfl,flat U sub.1,flat W (fun p hp => (mem_sdiff.mp hp).1)]
    exact parts U _ sub.1
  have strict : tailProduct W < tailProduct (W.image q) := by
    rw [flat W (fun p hp => (mem_sdiff.mp hp).1)]
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp
      have hp' : (1 : ℚ) < p := by exact_mod_cast base p (mem_sdiff.mp hp).1
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
    · intro p hp
      have h0 := base p (mem_sdiff.mp hp).1
      have inc := larger p (mem_sdiff.mp hp).1
      have lo : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
      have hi : (p : ℚ) < q p := by exact_mod_cast inc
      apply sub_lt_sub_left
      exact (inv_lt_inv₀ (lo.trans hi) lo).mpr hi
    · exact hW
  intro eq
  rw [combine,combineQ,← mul_assoc,← mul_assoc,← eq] at join
  exact (ne_of_lt (mul_lt_mul_of_pos_left strict hu)) join

#print axioms SolitaryNumber.ClubHeight.closed_pair_ne
end SolitaryNumber.ClubHeight
