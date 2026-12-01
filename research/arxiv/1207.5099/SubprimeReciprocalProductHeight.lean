import SubprimeReciprocalProducts

/-! An effective bound for every finite system of covered reciprocal products. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

theorem product_height {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (d : ι → ℕ) (support : τ → Finset ι) (hd : ∀ i, 0 < d i)
    (cover : ∀ i, ∃ t, i ∈ support t)
    (total : ∑ t, (1 : ℚ) / (∏ i ∈ support t, d i : ℕ) = 1) :
    Fintype.card τ * (∏ i, d i) ≤ Fintype.card τ ^ (2 ^ Fintype.card ι) := by
  classical
  let M := Fintype.card τ
  have chain (n : ℕ) (hn : n ≤ Fintype.card ι) :
      ∃ K : Finset ι, K.card = n ∧ M * (∏ j ∈ K, d j) ≤ M ^ (2 ^ n) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨K, hcard, hb⟩ := ih (by omega)
      have hK : K ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ] at hcard
        omega
      obtain ⟨i, hi, hstep⟩ := extend_product d support hd cover total K hK
      refine ⟨insert i K, by simp [hi, hcard], ?_⟩
      rw [Finset.prod_insert hi]
      calc
        _ = (M * (∏ j ∈ K, d j)) * d i := by ring
        _ ≤ (M ^ (2 ^ n)) * (M ^ (2 ^ n)) := Nat.mul_le_mul hb (hstep.trans hb)
        _ = M ^ (2 ^ (n+1)) := by rw [pow_succ 2 n, pow_mul, pow_two]
  obtain ⟨K, hc, hb⟩ := chain (Fintype.card ι) le_rfl
  have hk : K = Finset.univ := Finset.eq_univ_of_card K hc
  simpa [hk,M] using hb

#print axioms Arxiv.«1207.5099».CycleHeight.product_height

end Arxiv.«1207.5099».CycleHeight
