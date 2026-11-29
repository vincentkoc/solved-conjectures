import Erdos478CentralPhaseLaw

/-! # Transferring the exact one-loss event to the ordinary prime class 1 modulo 4 -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Filter Topology

def deficit (p H : ℕ) := (indices p H).card-(images p H).card

def selected (P : ℕ → Prop) (X : ℕ) := (Nat.primesLE X).filter P

theorem one_iff {p H : ℕ} [Fact p.Prime] {B : ℕ → ℕ} (good : Good B p)
    (odd : p%2=1) (hh : 2≤H) (sep : 2*H<middle p) (pos : 0<LogFarey.tailLevel B p)
    (adm : admissible 1 B p H) : deficit p H=1 ↔ p%4=1 := by
  have eq := (joint_law good odd hh (by omega) pos).2 adm
  rw [deficit,exact_deficit odd hh sep eq,←phase_residue odd (by have := double_middle odd;omega)]
  split_ifs <;> simp_all

private theorem count_transfer {P Q : ℕ → Prop} {B : ℕ → ℕ} {K X : ℕ}
    (transfer : ∀ p≥K,p.Prime → Good B p → P p → Q p) :
    (selected P X).card≤(selected Q X).card+((exceptional B X).card+K) := by
  have sub : selected P X ⊆ selected Q X ∪ (exceptional B X ∪ range K) := by
    intro p hp
    obtain ⟨mem,t⟩ := mem_filter.mp hp
    by_cases big : K≤p
    · by_cases good : Good B p
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,transfer p big (Nat.mem_primesLE.mp mem).2 good t⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem,good⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_range.mpr (by omega)))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le (exceptional B X) (range K)
  rw [card_range] at b
  omega

theorem one_loss_transfer {H B : ℕ → ℕ} (grow : Tendsto B atTop atTop)
    (eligible : ∀ᶠ p : ℕ in atTop,p.Prime → 2≤H p ∧ 2*H p<middle p ∧ admissible 1 B p (H p))
    (classes : Tendsto (fun X : ℕ => ((selected (fun p => p%4=1) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/2:ℝ))) :
    Tendsto (fun X : ℕ => ((selected (fun p => deficit p (H p)=1) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/2:ℝ)) := by
  have eventual : ∀ᶠ p : ℕ in atTop, p.Prime → Good B p → (deficit p (H p)=1 ↔ p%4=1) := by
    filter_upwards [eligible,(LogFarey.tail_level_grows grow).eventually_ge_atTop 1,eventually_ge_atTop 3] with p ok pos big
    intro hp good
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨hh,sep,adm⟩ := ok hp
    exact one_iff good (hp.eq_two_or_odd.resolve_left (by omega)) hh sep pos adm
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventual
  let E := fun X : ℕ => (((exceptional B X).card:ℝ)+K)/X.primeCounting
  have constLim : Tendsto (fun X : ℕ => (K:ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting)
  have err : Tendsto E atTop (𝓝 0) := by
    simpa only [E,add_div,Pi.add_apply,add_zero] using (good_density grow).add constLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using classes.sub err)
    (by simpa only [add_zero] using classes.add err)
  · intro X
    apply sub_le_iff_le_add.mpr
    change _ ≤ _+(((exceptional B X).card:ℝ)+K)/X.primeCounting
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast count_transfer (B:=B) (X:=X) (fun p h hp g => (hK p h hp g).2)
  · intro X
    change _ ≤ _+(((exceptional B X).card:ℝ)+K)/X.primeCounting
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast count_transfer (B:=B) (X:=X) (fun p h hp g => (hK p h hp g).1)

#print axioms one_iff
#print axioms one_loss_transfer
end
end Erdos478.CentralWindows
