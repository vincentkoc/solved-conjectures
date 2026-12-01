import Green9FourSymbolPopulations

/-! # Counting words with two rare symbols -/

open Green9FourTermProgressions Green9FourSymbolPopulations
open scoped BigOperators

namespace Green9RareSymbolCover

def box {n : ℕ} (B : Finset (ZMod 5)) (I : Finset (Fin n)) : Finset (Word (Fin n)) :=
  Fintype.piFinset (fun i ↦ if i ∈ I then Finset.univ else B)

theorem box_card {n : ℕ} (B : Finset (ZMod 5)) (I : Finset (Fin n)) (hB : B.card = 3) :
    (box B I).card = 5^I.card * 3^(n-I.card) := by
  rw [box, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_univ, ZMod.card, hB]
  rw [Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ I)]

theorem rare_covered {n d : ℕ} (hd : 2 * d ≤ n) (x : Word (Fin n)) (hx : ¬rich d x) :
    ∃ B ∈ (Finset.univ : Finset (ZMod 5)).powersetCard 3,
    ∃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * d), x ∈ box B I := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_rare hx
  let B : Finset (ZMod 5) := Finset.univ \ {a, b}
  have hB : B.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]
    decide
  let P := Finset.univ.filter (fun i ↦ x i = a)
  let Q := Finset.univ.filter (fun i ↦ x i = b)
  have hu : (P∪Q).card ≤ 2 * d := by
    have hr := Finset.card_union_le P Q
    change P.card < d at ha
    change Q.card < d at hb
    omega
  obtain ⟨I, hI, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (P∪Q))
    hu (by simpa using hd)
  refine ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩,
    I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i ∈ I
  · simp [hi]
  · have hnot : i ∉ P∪Q := fun h ↦ hi (hI h)
    simpa [hi, B, P, Q, not_or] using hnot

open scoped Classical in
theorem rare_bound {n d : ℕ} (hd : 2 * d ≤ n) :
    (Finset.univ.filter (fun x : Word (Fin n) ↦ ¬rich d x)).card ≤
      10 * n.choose (2 * d) * (5^(2 * d) * 3^(n-2 * d)) := by
  classical
  let T := (Finset.univ : Finset (ZMod 5)).powersetCard 3
  let U := (Finset.univ : Finset (Fin n)).powersetCard (2 * d)
  have h := Finset.card_le_card (show Finset.univ.filter (fun x : Word (Fin n) ↦ ¬rich d x) ⊆
      T.biUnion (fun B ↦ U.biUnion (box B)) from by
    intro x hx
    obtain ⟨B, hB, I, hI, hx⟩ := rare_covered hd x (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_biUnion.mpr ⟨I, hI, hx⟩⟩)
  calc
    _ ≤ _ := h
    _ ≤ ∑ B ∈ T, (U.biUnion (box B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, ∑ _ ∈ U, 5^(2 * d) * 3^(n-2 * d) := by
      refine Finset.sum_le_sum fun B hB ↦ (Finset.card_biUnion_le).trans ?_
      apply Finset.sum_le_sum
      intro I hI
      rw [box_card B I (Finset.mem_powersetCard.mp hB).2, (Finset.mem_powersetCard.mp hI).2]
    _ = _ := by simp [T, U, Nat.mul_assoc]; norm_num [Nat.choose]

end Green9RareSymbolCover
