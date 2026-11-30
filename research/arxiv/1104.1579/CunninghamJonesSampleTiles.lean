import CunninghamJonesNormMask
import CunninghamJonesSparseScales

/-! Every sufficiently large sample size lies in a tile with at most one norm obstruction. -/
namespace CunninghamChain.JonesParameterScales
open Finset Real

def cutoff (X : ℕ) := 2^(X.log2/16)

theorem cutoff_of_tile {k X : ℕ} (lo : scale (k+4)≤X) : scale k ≤ cutoff X := by
  have xp : 0<X := lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) lo
  have idx := (Nat.le_log2 xp.ne').mpr lo
  change 2^(k+4) ≤ X.log2 at idx
  rw [pow_add] at idx
  norm_num1 at idx
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_small {X : ℕ} (hx : 0<X) : cutoff X ≤ ⌊(X:ℝ)^(1/16:ℝ)⌋₊ := by
  have natbound : (cutoff X)^16 ≤ X := by
    unfold cutoff
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show X.log2/16*16 ≤ X.log2 by omega)).trans (Nat.log2_self_le hx.ne')
  have realbound : ((cutoff X:ℕ):ℝ)^16 ≤ X := by exact_mod_cast natbound
  apply Nat.le_floor
  calc
    (cutoff X:ℝ) = (((cutoff X:ℝ)^16):ℝ)^(1/16:ℝ) := by
      rw [←rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) realbound (by norm_num)

theorem tile_exists {X : ℕ} (hx : scale 10 ≤ X) :
    ∃ k : ℕ, 6 ≤ k ∧ scale (k+4) ≤ X ∧ X < scale (k+5) := by
  have xp : 0<X := lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hx
  have ix : 2^10 ≤ X.log2 := (Nat.le_log2 xp.ne').mpr hx
  have lp : 0 < X.log2 := by omega
  have jy : 10 ≤ X.log2.log2 := (Nat.le_log2 lp.ne').mpr ix
  let k := X.log2.log2-4
  have ident : k+4=X.log2.log2 := by dsimp [k];omega
  refine ⟨k,by dsimp [k];omega,?_,?_⟩
  · unfold scale
    rw [ident]
    exact (Nat.pow_le_pow_right (by decide) (Nat.log2_self_le lp.ne')).trans (Nat.log2_self_le xp.ne')
  · unfold scale
    rw [show k+5=X.log2.log2+1 by omega]
    exact (Nat.lt_log2_self (n:=X)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_log2_self (n:=X.log2)))

theorem tile_mask {k T X : ℕ} (hk : 6≤k) (lo : scale (k+4)≤X) (hi : T ≤ scale (k+5)) :
    (candidates (cutoff X) T).card ≤ 1 := by
  have sub : candidates (cutoff X) T ⊆ candidates (scale k) T := by
    intro t h
    obtain ⟨rt,ct⟩ := mem_filter.mp h
    have ⟨lower,upper⟩ := mem_Ioc.mp rt
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(cutoff_of_tile lo).trans_lt lower,upper⟩,ct⟩
  exact (card_le_card sub).trans (tile_candidates hk hi)

theorem clear_mask {k T X : ℕ} (clear : ¬suspect k) (lo : scale (k+4)≤X)
    (hi : T ≤ scale (k+5)) : candidates (cutoff X) T=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨range,ct⟩ := mem_filter.mp ht
  obtain ⟨low,high⟩ := mem_Ioc.mp range
  exact clear ⟨t,mem_Ioc.mpr ⟨(cutoff_of_tile lo).trans_lt low,high.trans hi⟩,ct⟩

theorem mask_card {T X : ℕ} (hx : scale 10 ≤ X) (ht : T≤X) :
    (candidates (cutoff X) T).card ≤ 1 := by
  obtain ⟨k,hk,lo,hi⟩ := tile_exists hx
  exact tile_mask hk lo (ht.trans hi.le)

#print axioms cutoff_of_tile
#print axioms cutoff_small
#print axioms tile_exists
#print axioms tile_mask
#print axioms clear_mask
#print axioms mask_card
end CunninghamChain.JonesParameterScales
