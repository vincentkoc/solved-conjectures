import PittelUniqueReversedPair

/-! Evaluate the leading multiplicity coefficient by summing over unordered firm pairs. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

def multipleTest (s : ℕ) : ℝ := if 1<s then 1 else 0

theorem votes_iff_multiple {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    {i k : Fin n} (hik : i≠k) (hr : ReversedPair hn r i k) (w : Fin (n^2-2) → Equiv.Perm (Fin n)) :
    1<slotCount r w ↔ VotesForSwitch r w i k := by
  have hd : n^2≤n^2-2+2 := by omega
  rw [tight_nonunique_iff hn hd r hc w]
  constructor
  · rintro ⟨j,l,hjl,hr',wv⟩
    rcases unique_reversed hn r hc hik hjl hr hr' with H | H
    · simpa only [H.1,H.2] using wv
    · simpa only [H.1,H.2,VotesForSwitch,and_comm] using wv
  · exact fun h => ⟨i,k,hik,hr,h⟩

theorem sorted_of_reversed {n : ℕ} {W : Type*} (hn : 2 ≤ n) (r : Rows n W) {i k : Fin n}
    (hik : i≠k) (hr : ReversedPair hn r i k) : ∃ p : FirmPair n, ReversedPair hn r p.val.1 p.val.2 := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact ⟨⟨(i,k),h⟩,hr⟩
  · exact ⟨⟨(k,i),h⟩,hr.2,hr.1⟩

theorem pair_weight {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r) :
    weight multipleTest r=∑ p : FirmPair n, if ReversedPair hn r p.val.1 p.val.2 then (1:ℝ)/4 else 0 := by
  classical
  have hd : n^2≤n^2-2+2 := by omega
  by_cases h : ∃ p : FirmPair n, ReversedPair hn r p.val.1 p.val.2
  · obtain ⟨p,hp⟩ := h
    rw [sum_eq_single p,if_pos hp]
    · have fi := first_injective_of_tight_pair hn hd r hc p.property.ne hp
      have ne := fi.ne p.property.ne
      unfold weight multipleTest
      simp_rw [votes_iff_multiple hn r hc p.property.ne hp]
      convert! double_vote _ _ ne _ _ p.property.ne using 2
      funext w
      unfold VotesForSwitch
      split_ifs <;> rfl
    · intro q _ hq
      exact if_neg (fun h => hq (sorted_reversed_unique hn r hc p q hp h))
    · simp
  · have empty (p : FirmPair n) : ¬ReversedPair hn r p.val.1 p.val.2 := fun hp => h ⟨p,hp⟩
    have single (w : Fin (n^2-2) → Equiv.Perm (Fin n)) : ¬1<slotCount r w := by
      intro H
      obtain ⟨i,k,hik,hr,_⟩ := (tight_nonunique_iff hn hd r hc w).mp H
      exact h (sorted_of_reversed hn r hik hr)
    simp [weight,multipleTest,empty,single,avg_const]

theorem multiplicity_coefficient {n : ℕ} (hn : 2 ≤ n) :
    coefficient n (n^2-2) multipleTest =
      (n.choose 2:ℝ)*(n^2-2).factorial/4 := by
  classical
  unfold coefficient
  simp_rw [fun r : {r : Rows n (Fin (n^2-2)) // Covers r} => pair_weight hn r.val r.property]
  rw [sum_comm]
  have per (p : FirmPair n) :
      (∑ r : {r : Rows n (Fin (n^2-2)) // Covers r}, if ReversedPair hn r.val p.val.1 p.val.2
        then (1:ℝ)/4 else 0)=(n^2-2).factorial/4 := by
    have H := reversed_card hn p.property.ne
    rw [Fintype.card_subtype] at H
    simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
    rw [H]
    ring
  simp only [per,sum_const,card_univ,card_firm_pairs,nsmul_eq_mul]
  ring

#print axioms Arxiv.«1701.08900».RankPatterns.pair_weight
#print axioms Arxiv.«1701.08900».RankPatterns.multiplicity_coefficient

end Arxiv.«1701.08900».RankPatterns
