import SingmasterMultiplicityDefects

/-! A finite envelope for values from the fourth and deeper diagonals. -/
namespace Singmaster.MultiplicityGaps

open Finset

noncomputable def deepValues (d X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (beyond d)

private theorem row_power {n k d X : ℕ} (hd : d≤k) (hn : 2*k≤n)
    (hx : n.choose k≤X) : (n+1-d)^d ≤ d.factorial*X := by
  have b := n.pow_sub_le_descFactorial d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at b
  exact b.trans (Nat.mul_le_mul_left _ ((lower_half_mono hd hn).trans hx))

private theorem fourth_envelope {n k L : ℕ} (hd : 4≤k) (hn : 2*k≤n)
    (hx : n.choose k≤L^8) : n < 4+3*L^2 := by
  have b := row_power hd hn hx
  have c : (4 : ℕ).factorial * L^8 ≤ (3*L^2)^4 := by
    norm_num [Nat.factorial]; ring_nf; omega
  have m := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp (b.trans c)
  omega

private theorem eighth_envelope {n k L : ℕ} (hd : 8≤k) (hn : 2*k≤n)
    (hx : n.choose k≤L^8) : n < 8+4*L := by
  have b := row_power hd hn hx
  have c : (8 : ℕ).factorial * L^8 ≤ (4*L)^8 := by
    norm_num [Nat.factorial]; ring_nf; omega
  have m := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≠ 0)).mp (b.trans c)
  omega

theorem deep_value_count {X L : ℕ} (hX : X≤L^8) :
    (deepValues 4 X).card ≤ 4*(4+3*L^2)+(8+4*L)^2 := by
  classical
  let small := (range (4+3*L^2) ×ˢ Ico 4 8).image (fun z : ℕ × ℕ => z.1.choose z.2)
  let large := (range (8+4*L) ×ˢ range (8+4*L)).image (fun z : ℕ × ℕ => z.1.choose z.2)
  have cover : deepValues 4 X ⊆ small ∪ large := by
    intro t ht
    obtain ⟨le,n,k,hd,hn,eq⟩ := mem_filter.mp ht
    have hx : n.choose k≤L^8 := eq ▸ (show t≤X by simpa using le).trans hX
    by_cases hk : k<8
    · apply mem_union_left
      exact mem_image.mpr ⟨(n,k),mem_product.mpr ⟨mem_range.mpr (fourth_envelope hd hn hx),
        mem_Ico.mpr ⟨hd,hk⟩⟩,eq⟩
    · apply mem_union_right
      have r := eighth_envelope (by omega : 8≤k) hn hx
      exact mem_image.mpr ⟨(n,k),mem_product.mpr ⟨mem_range.mpr r,mem_range.mpr (by omega)⟩,eq⟩
  have h := (card_le_card cover).trans (card_union_le small large)
  apply h.trans
  have a : small.card ≤ (4+3*L^2)*4 := by
    simpa [small,card_product] using
      (card_image_le (s:=range (4+3*L^2) ×ˢ Ico 4 8) (f:=fun z : ℕ × ℕ => z.1.choose z.2))
  have b : large.card ≤ (8+4*L)^2 := by
    simpa [large, card_product, sq] using
      (card_image_le (s:=range (8+4*L) ×ˢ range (8+4*L)) (f:=fun z : ℕ × ℕ => z.1.choose z.2))
  rw [Nat.mul_comm 4]
  exact Nat.add_le_add a b

#print axioms Singmaster.MultiplicityGaps.deep_value_count

end Singmaster.MultiplicityGaps
