import SubprimeReciprocalProductExtension

/-! A finite cover by reciprocal products bounds each successive missing factor. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

theorem extend_product {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (d : ι → ℕ) (support : τ → Finset ι) (hd : ∀ i, 0 < d i)
    (cover : ∀ i, ∃ t, i ∈ support t)
    (total : ∑ t, (1 : ℚ) / (∏ i ∈ support t, d i : ℕ) = 1)
    (K : Finset ι) (hK : K ≠ Finset.univ) :
    ∃ i ∉ K, d i ≤ Fintype.card τ * ∏ j ∈ K, d j := by
  classical
  let outside := Finset.univ \ K
  have hex : outside.Nonempty := by
    by_contra! h
    apply hK
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    have hh : j ∈ outside := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    simp [h] at hh
  obtain ⟨i, hi, hmin⟩ := outside.exists_min_image d hex
  have hiK := (Finset.mem_sdiff.mp hi).2
  refine ⟨i, hiK, ?_⟩
  let good := Finset.univ.filter (fun t => support t ⊆ K)
  have mem_good (t : τ) : t ∈ good ↔ support t ⊆ K := by simp [good]
  apply next_factor_bound good (fun t => ∏ j ∈ support t, d j)
      (Finset.prod_pos (fun j _ => hd j)) (hd i) (fun _ => Finset.prod_pos (fun j _ => hd j))
  · intro t ht
    exact Finset.prod_dvd_prod_of_subset _ _ _ ((mem_good t).mp ht)
  · obtain ⟨t, ht⟩ := cover i
    exact ⟨t, fun h => hiK ((mem_good t).mp h ht)⟩
  · intro t ht
    have hnot : ¬support t ⊆ K := fun h => ht ((mem_good t).mpr h)
    obtain ⟨j, hj, hjK⟩ := Finset.not_subset.mp hnot
    exact (hmin j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjK⟩)).trans
      (Nat.le_of_dvd (Finset.prod_pos (fun a _ => hd a)) (Finset.dvd_prod_of_mem d hj))
  · exact total

#print axioms Arxiv.«1207.5099».CycleHeight.extend_product

end Arxiv.«1207.5099».CycleHeight
