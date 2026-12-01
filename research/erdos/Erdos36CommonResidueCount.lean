import Erdos36MovingWindowWeights

/-! After fixing both window offsets, giving two coarse cells the same
fine residue keeps the signed lag fixed. Their initial cell and residue
can be recovered from the fine pair. -/

open Finset Erdos36 Erdos36MovingWindowWeights

namespace Erdos36CommonResidueCount

theorem block_div (i : ℤ) {L r : ℕ} (hr : r<L) :
    (i*(L:ℤ)+r)/(L:ℤ)=i := by
  have l0 : (L:ℤ)≠0 := by omega
  rw [add_comm,Int.add_mul_ediv_right _ _ l0,Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hr),zero_add]

theorem count_residues (A B J : Finset ℤ) (k a b : ℤ) (L : ℕ) :
    ∑ i∈J,∑ r∈range L,bit A (i*(L:ℤ)+r+a)*bit B ((i-k)*(L:ℤ)+r+b)
      ≤ (Overlap A B (k*(L:ℤ)+a-b) : ℝ) := by
  classical
  let pairs := J ×ˢ range L
  let f (v : ℤ × ℕ) : ℤ × ℤ := (v.1*(L:ℤ)+v.2+a,(v.1-k)*(L:ℤ)+v.2+b)
  let keep := pairs.filter (fun v => (f v).1∈A ∧ (f v).2∈B)
  have inj : Set.InjOn f keep := by
    rintro ⟨i,r⟩ h ⟨j,s⟩ g eq
    have eq' := congrArg Prod.fst eq
    change i*(L:ℤ)+r+a=j*(L:ℤ)+s+a at eq'
    have e := add_right_cancel eq'
    have rL : r<L := mem_range.mp (mem_product.mp (mem_filter.mp h).1).2
    have sL : s<L := mem_range.mp (mem_product.mp (mem_filter.mp g).1).2
    have quot := congrArg (fun u : ℤ => u/L) e
    rw [block_div i rL,block_div j sL] at quot
    subst j
    congr 1
    exact_mod_cast add_left_cancel e
  have sub : keep.image f ⊆ (A.product B).filter (fun p => p.1-p.2=k*(L:ℤ)+a-b) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hv).2,by dsimp [f]; ring⟩
  have cap : keep.card ≤ Overlap A B (k*(L:ℤ)+a-b) := by
    rw [←card_image_of_injOn inj]
    exact card_le_card sub
  calc
    _ = ∑ v∈pairs,bit A (f v).1*bit B (f v).2 := (sum_product' _ _ _).symm
    _ = ∑ v∈pairs,(if (f v).1∈A ∧ (f v).2∈B then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases ha : (f v).1∈A <;> by_cases hb : (f v).2∈B <;> simp [bit,ha,hb]
    _ = (keep.card:ℝ) := by simp [keep]
    _ ≤ _ := by exact_mod_cast cap

end Erdos36CommonResidueCount
