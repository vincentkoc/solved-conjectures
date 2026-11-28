import CunninghamPopularGapSieve
import CunninghamGapClosePairs

/-! A finite pair count through the number of representations of each positive gap. -/
namespace CunninghamChain.PopularGaps
open Finset

private lemma pairWeight_le (A : Finset ℕ) (H : ℕ) :
    GapWindow.pairWeight H A A ≤ H*∑ i∈range H,(starts A (i+1)).card := by
  classical
  let D (a : ℕ) := (range H).filter fun i => a+(i+1)∈A
  have one (a : ℕ) : (∑ b∈A, GapWindow.weight H a b) ≤ H*(D a).card := by
    let B := A.filter fun b => a<b ∧ b<a+H
    have trim : (∑ b∈B, GapWindow.weight H a b) = ∑ b∈A, GapWindow.weight H a b := by
      apply sum_subset (filter_subset ..)
      intro b hb no
      by_cases lt : a<b
      · have far : a+H≤b := by by_contra! near; exact no (mem_filter.mpr ⟨hb,lt,near⟩)
        simp [GapWindow.weight,lt,Nat.sub_eq_zero_of_le (by omega : H≤b-a)]
      · simp [GapWindow.weight,lt]
    have card : B.card≤(D a).card := by
      apply card_le_card_of_injOn (fun b => b-(a+1))
      · intro b hb
        obtain ⟨here,low,up⟩ := mem_filter.mp hb
        apply mem_filter.mpr
        exact ⟨mem_range.mpr (by dsimp;omega),by simpa only [show a+(b-(a+1)+1)=b by omega] using here⟩
      · intro b hb c hc eq
        have := (mem_filter.mp hb).2.1
        have := (mem_filter.mp hc).2.1
        dsimp at eq
        omega
    rw [←trim]
    calc _ ≤ ∑ _b∈B,H := sum_le_sum fun b _ => by unfold GapWindow.weight;split <;> omega
         _ = H*B.card := by simp [mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left H card
  have tot : (∑ a∈A,(D a).card)=∑ i∈range H,(starts A (i+1)).card := by
    simp only [D,starts,card_filter]
    rw [sum_comm]
  exact (sum_le_sum fun a _ => one a).trans_eq (by rw [←mul_sum,tot])

/-- Many seeds and a sufficiently long gap window force many pairs on average. -/
theorem gap_sum_lower {A : Finset ℕ} {N H : ℕ} (inside : ∀ a∈A,a≤N)
    (short : H≤N) (many : 4*N≤H*A.card) (hp : 0<H) :
    H*A.card^2 ≤ 8*N*(∑ i∈range H,(starts A (i+1)).card) := by
  let S := ∑ i∈range H,(starts A (i+1)).card
  let X := H*A.card
  have close := GapWindow.close_pairs A inside H
  have cap := pairWeight_le A H
  change GapWindow.pairWeight H A A ≤ H*S at cap
  have step : X^2≤(2*N)*(X+2*(H*S)) := close.trans (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cap) X))
  have q : X^2 ≤ 8*N*(H*S) := by
    have h := Nat.mul_le_mul_right X many
    change 4*N*X ≤ X*X at h
    nlinarith only [step,h]
  change H*A.card^2≤8*N*S
  apply Nat.le_of_mul_le_mul_left _ hp
  calc H*(H*A.card^2)=X^2 := by dsimp [X];ring
       _ ≤ 8*N*(H*S) := q
       _ = _ := by ring

#print axioms gap_sum_lower
end CunninghamChain.PopularGaps
