import SolitaryLargeTailPartition
import SolitaryEulerRounding

/-! Small normalized discrepancy forces an exact equality at a bounded initial segment. -/
open Finset
namespace SolitaryNumber.ClubHeight

def windowBase (A B K : ℕ) := max 1 (2*max A B*K)
def windowHeight (A B K : ℕ) := (windowBase A B K)^(4^K-1)

theorem rounded_prefix (L R : Finset ℕ) (A B K : ℕ) (kl : L.card ≤ K) (kr : R.card ≤ K)
    (pos : ∀ v ∈ L ∪ R, 0 < v)
    (near : 2*(windowHeight A B K : ℚ)*|(A : ℚ)*tailProduct L-(B : ℚ)*tailProduct R| < 1) :
    ∃ S ⊆ L ∪ R, Initial (L ∪ R) S ∧ (∏ v ∈ S,v) ≤ windowHeight A B K ∧
      A*scale S L = B*scale S R := by
  let C := windowBase A B K
  obtain ⟨S,sub,ini,prod,large⟩ := large_tail_partition (L ∪ R) C
  let D := ∏ v ∈ S,v
  have small : D ≤ windowHeight A B K := by
    apply prod.trans
    apply Nat.pow_le_pow_right (le_max_left 1 _)
    apply Nat.sub_le_sub_right
    rw [show 4^K=2^(2*K) by rw [pow_mul]; rfl]
    apply Nat.pow_le_pow_right (by decide)
    have h := (card_le_card sub).trans (card_union_le L R)
    omega
  refine ⟨S,sub,ini,small,?_⟩
  let t := C*D+1
  have loL (v : ℕ) (hv : v ∈ L\S) : t ≤ v :=
    large _ (mem_sdiff.mpr ⟨mem_union_left R (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  have loR (v : ℕ) (hv : v ∈ R\S) : t ≤ v :=
    large _ (mem_sdiff.mpr ⟨mem_union_right L (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  have capacity (F : Finset ℕ) (a : ℕ) (bound : a ≤ max A B) (k : F.card ≤ K) :
      2*(a*scale S F)*(F\S).card < t := by
    have first : 2*(a*scale S F)*(F\S).card ≤ 2*(max A B*D)*K := Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul bound (scale_le S F))) ((card_le_card sdiff_subset).trans k)
    have rearr : 2*(max A B*D)*K=(2*max A B*K)*D := by ring
    exact Nat.lt_succ_of_le (first.trans (rearr.le.trans (Nat.mul_le_mul_right D (le_max_right ..))))
  apply round_tail _ _ _ _ t (by dsimp [t]; omega)
    (capacity L A (le_max_left ..) kl) (capacity R B (le_max_right ..) kr) loL loR
  rw [scaled_discrepancy _ _ _ _ _ (fun p hp => pos p (sub hp)),abs_mul,
    abs_of_nonneg (Finset.prod_nonneg (by intros; positivity))]
  have dr : (∏ v ∈ S,(v : ℚ)) ≤ (windowHeight A B K : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast small
  have cmp := mul_le_mul_of_nonneg_right dr (abs_nonneg ((A : ℚ)*tailProduct L-(B : ℚ)*tailProduct R))
  linarith

#print axioms SolitaryNumber.ClubHeight.rounded_prefix
end SolitaryNumber.ClubHeight
