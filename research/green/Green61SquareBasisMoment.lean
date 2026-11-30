import Green61SelectedSquareEdges
import Green61SquareDifferenceDivisors

/-! # An integer lower bound for two finite bases covering the first n squares -/

open Finset Green61CommonNeighbourCounts Green61SelectedSquareEdges Green61SquareDifferenceDivisors
open scoped Classical Pointwise

namespace Green61SquareBasisMoment

def divisorMax (n : ℕ) := (Icc 1 (n^2)).sup fun d => d.divisors.card

def weight (n a c : ℕ) := if Nat.dist a c ≤ n^2 then (Nat.dist a c).divisors.card else 0

theorem weight_bound (n a c : ℕ) (ne : a ≠ c) : weight n a c ≤ divisorMax n := by
  by_cases h : Nat.dist a c ≤ n^2
  · rw [weight,if_pos h]
    apply Finset.le_sup (f:=fun d : ℕ => d.divisors.card)
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun z => ne (Nat.eq_of_dist_eq_zero z)),h⟩
  · simp [weight,h]

theorem filtered_common (n : ℕ) (B : Finset ℕ) (R : ℕ → ℕ → Prop)
    (onlySquares : ∀ a b, R a b → hit n a b) {a c : ℕ} (ne : a ≠ c) :
    common B R a c ≤ weight n a c := by
  have sub : common B R a c ≤ common B (hit n) a c := by
    apply card_le_card
    intro b hb
    obtain ⟨inB,h,k⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨inB,onlySquares a b h,onlySquares c b k⟩
  by_cases small : Nat.dist a c ≤ n^2
  · rw [weight,if_pos small]
    exact sub.trans (common_bound B ne)
  · rw [weight,if_neg small]
    have emp : (B.filter fun b => hit n a b ∧ hit n c b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := (mem_filter.mp hb).2
      have ap := Nat.pow_le_pow_left (mem_Icc.mp hp).2 2
      have cp := Nat.pow_le_pow_left (mem_Icc.mp hq).2 2
      apply small
      rcases le_total a c with ac | ca
      · rw [Nat.dist_eq_sub_of_le ac]; omega
      · rw [Nat.dist_eq_sub_of_le_right ca]; omega
    simpa only [common,emp,card_empty] using sub

theorem two_bases (n : ℕ) (A B : Finset ℕ) (cover : (Icc 1 n).image (·^2) ⊆ A+B) :
    n^2 ≤ B.card * (n + ∑ a ∈ A, ∑ c ∈ A.erase a, weight n a c) := by
  obtain ⟨T,sub,size,squares,_⟩ := choose_edges n A B cover
  let R := fun a b => (a,b) ∈ T
  have eq : edges A B R = n := (entries A B T sub).trans size
  have onlySquares (a b : ℕ) (h : R a b) : hit n a b := squares (a,b) h
  have est := weighted A B R (weight n) (fun i _ j _ ne => filtered_common n B R onlySquares ne)
  simpa only [eq] using est

theorem cubic (n : ℕ) (A : Finset ℕ) (cover : (Icc 1 n).image (·^2) ⊆ A+A) :
    n^2 ≤ A.card^3 * (1+divisorMax n) := by
  have est := two_bases n A A cover
  obtain ⟨T,sub,size,_,_⟩ := choose_edges n A A cover
  have count : n ≤ A.card*A.card := by simpa only [size,card_product] using card_le_card sub
  have sumle : (∑ a ∈ A, ∑ c ∈ A.erase a, weight n a c) ≤ A.card*A.card*divisorMax n := by
    calc
      _ ≤ ∑ a ∈ A, ∑ _ ∈ A.erase a, divisorMax n := by
        apply sum_le_sum
        intro a _
        exact sum_le_sum fun c hc => weight_bound n a c (ne_of_mem_erase hc).symm
      _ ≤ ∑ _ ∈ A, A.card*divisorMax n := by
        apply sum_le_sum
        intro a _
        simp only [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
      _ = _ := by simp [Nat.mul_assoc]
  calc
    n^2 ≤ _ := est
    _ ≤ A.card*(A.card*A.card + A.card*A.card*divisorMax n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add count sumle)
    _ = _ := by ring

#print axioms weight_bound
#print axioms filtered_common
#print axioms two_bases
#print axioms cubic

end Green61SquareBasisMoment
