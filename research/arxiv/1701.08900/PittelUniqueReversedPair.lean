import PittelPrescribedSwitchCount

/-! At excess two a reversed pair, if present, is unique up to interchanging its firms. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

abbrev FirmPair (n : ℕ) := {z : Fin n × Fin n // z.1<z.2}

def smallerThan (n : ℕ) : FirmPair n ≃ (Σ j : Fin n, Fin j.val) where
  toFun z := ⟨z.val.2,⟨z.val.1.val,z.property⟩⟩
  invFun z := ⟨(⟨z.2.val,lt_trans z.2.isLt z.1.isLt⟩,z.1),z.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_firm_pairs (n : ℕ) : Fintype.card (FirmPair n)=n.choose 2 := by
  rw [Fintype.card_congr (smallerThan n),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  trans ∑ i ∈ range n, i
  · exact Fin.sum_univ_eq_sum_range (fun i => i) n
  · rw [sum_range_id,Nat.choose_two_right]

theorem unique_reversed {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    {i k j l : Fin n} (hik : i≠k) (hjl : j≠l) (hr : ReversedPair hn r i k)
    (hr' : ReversedPair hn r j l) : (j=i ∧ l=k) ∨ (j=k ∧ l=i) := by
  have hd : n^2≤n^2-2+2 := by have := Nat.mul_le_mul hn hn;rw [pow_two];omega
  have fi := first_injective_of_tight_pair hn hd r hc hik hr
  have inj := (read_bijective hn hik (⟨⟨r,hc⟩,hr⟩ : ReversedCover hn i k)).1
  by_cases hj : j=k
  · subst j
    exact Or.inr ⟨rfl,fi (hr'.2.trans hr.1.symm)⟩
  by_cases hl : l=k
  · subst l
    exact Or.inl ⟨fi (hr'.1.trans hr.1.symm),rfl⟩
  let z : FreeSlots hn k := ⟨(j,firstSlots j),fun h => hj (congrArg Prod.fst h),
    fun h => hj (congrArg Prod.fst h)⟩
  let z' : FreeSlots hn k := ⟨(l,nextSlots hn),fun h => hl (congrArg Prod.fst h),
    fun h => hl (congrArg Prod.fst h)⟩
  exact (hjl (congrArg (fun z : FreeSlots hn k => z.val.1) (inj (a₁:=z) (a₂:=z') hr'.1))).elim

theorem sorted_reversed_unique {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    (p q : FirmPair n) (hp : ReversedPair hn r p.val.1 p.val.2)
    (hq : ReversedPair hn r q.val.1 q.val.2) : q=p := by
  rcases unique_reversed hn r hc p.property.ne q.property.ne hp hq with H | H
  · exact Subtype.ext (Prod.ext H.1 H.2)
  · have h := q.property
    rw [H.1,H.2] at h
    exact (p.property.asymm h).elim

#print axioms Arxiv.«1701.08900».RankPatterns.card_firm_pairs
#print axioms Arxiv.«1701.08900».RankPatterns.sorted_reversed_unique

end Arxiv.«1701.08900».RankPatterns
