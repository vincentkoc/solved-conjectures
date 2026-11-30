import CrystalCountingGrowth

/-! A finite cover of the possible non-cubic decompositions, uniform in the product cutoff. -/

open Finset Real

namespace Arxiv.«1601.03081».CrystalFrequency

noncomputable def cut (e N : ℕ) : ℕ := ⌊(N : ℝ)^((e : ℝ)⁻¹)⌋₊

theorem le_cut {u e N : ℕ} (he : 0 < e) (h : u^e ≤ N) : u ≤ cut e N := by
  apply (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) _)).mpr
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg u) (Nat.cast_nonneg N)
    (by exact_mod_cast he)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast h

noncomputable def cover (N : ℕ) : Finset ℕ :=
  (range 50 ∪ (range (cut 4 N + 1)).image (value 4)) ∪
    ((range (cut 5 N + 1)) ×ˢ (range (Nat.log 2 N+1))).image
      (fun p => value (p.1+3) p.2)

theorem cover_card (N : ℕ) : (cover N).card ≤
    50 + (cut 4 N + 1) + (cut 5 N+1)*(Nat.log 2 N+1) := by
  unfold cover
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    simpa only [card_range] using Nat.add_le_add_left
      (card_image_le (s := range (cut 4 N+1)) (f := value 4)) 50
  · exact le_trans card_image_le (by simp)

private theorem cubic_at_one (d : ℕ) :
    2*row (d+5) 1-1 = firstA (d+2) ∧ 2*row (d+5) 2-1 = firstB (d+2) := by
  simp [row, firstA, firstB]
  constructor <;> ring_nf

theorem covered_or_cubic {N n a b : ℕ} (h : IsCrystalWithComponents n a b)
    (ab : a ≤ b) (hn : n ≤ N) :
    n ∈ cover N ∨ ∃ u, a = firstA u ∧ b = firstB u := by
  obtain ⟨x,y,q,hx,hxy,ax,byy,e⟩ := half_coordinates h ab
  have nprod := h.2.2.2.1
  by_cases small : q<4
  · have hy := small_row small hx hxy e
    have na : a≤7 := by omega
    have nb : b≤7 := by omega
    have h49 := nprod.trans_le (Nat.mul_le_mul na nb)
    exact .inl (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
  obtain ⟨i, ix, iy⟩ := row_covers (by omega : 2≤q) (by omega) hxy e
  have nv : n = value q i := by rw [value, ix, iy, ← ax, ← byy, nprod]
  by_cases para : q=4
  · subst q
    have low : (i+1)^4 ≤ n := by
      have xa : x≤a := by omega
      have xb : x≤b := by omega
      calc
        _ = x*x := by rw [← ix, parabolic]; ring
        _ ≤ _ := nprod ▸ Nat.mul_le_mul xa xb
    have hc := le_cut (by decide) (low.trans hn)
    exact .inl (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨i, mem_range.mpr (by omega), nv.symm⟩)))
  have hq : 5≤q := by omega
  have ip : i ≠ 0 := fun z => by subst i; change 1=x at ix; omega
  by_cases one : i=1
  · subst i
    obtain ⟨d,rfl⟩ : ∃ d, q=d+5 := ⟨q-5,by omega⟩
    obtain ⟨a1,b1⟩ := cubic_at_one d
    exact .inr ⟨d+2, by rw [ax,← ix,a1], by rw [byy,← iy,b1]⟩
  obtain ⟨hq5,hi2⟩ := row_sizes hq (show 2 ≤ i by omega)
  have vN := nv.symm.trans_le hn
  have c1 := le_cut (by decide) (hq5.trans vN)
  have c2 := Nat.le_log_of_pow_le (by decide) (hi2.trans vN)
  refine .inl (mem_union_right _ (mem_image.mpr ⟨(q-3,i), mem_product.mpr
    ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩))
  simpa [Nat.sub_add_cancel (by omega : 3 ≤ q)] using nv.symm

#print axioms Arxiv.«1601.03081».CrystalFrequency.cover_card
#print axioms Arxiv.«1601.03081».CrystalFrequency.covered_or_cubic

end Arxiv.«1601.03081».CrystalFrequency
