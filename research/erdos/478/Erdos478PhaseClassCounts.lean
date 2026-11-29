import Erdos478PhaseSampleEmbedding
import Erdos478RemainingSampleEntropy
import Mathlib.Data.Nat.Cast.Order.Field

/-! # The number of candidate indices in one arithmetic progression inside a window -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section

theorem phase_class_card (b h m z : ℕ) :
    (part (Ico b (b+h)) (fun n => n % m) z).card≤h/m+1 := by
  let S := part (Ico b (b+h)) (fun n => n % m) z
  let q (n : ℕ) := (n-b)/m
  have subs : S.image q ⊆ range (h/m+1) := by
    rintro _ hn
    obtain ⟨n,hnS,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hnS).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have inj : Set.InjOn q (S:Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨hxI,rx⟩ := mem_filter.mp hx
    obtain ⟨hyI,ry⟩ := mem_filter.mp hy
    have lx := (mem_Ico.mp hxI).1
    have ly := (mem_Ico.mp hyI).1
    have e : x ≡ y [MOD m] := rx.trans ry.symm
    have e' : (x-b)+b ≡ (y-b)+b [MOD m] := by simpa only [Nat.sub_add_cancel lx,Nat.sub_add_cancel ly] using e
    have same : (x-b)%m=(y-b)%m := Nat.ModEq.add_right_cancel' b e'
    have a := Nat.mod_add_div (x-b) m
    have c := Nat.mod_add_div (y-b) m
    change (x-b)/m=(y-b)/m at eq
    rw [same,eq] at a
    omega
  simpa only [card_image_of_injOn inj,card_range] using card_le_card subs

theorem phase_class_real (b h m z : ℕ) :
    ((part (Ico b (b+h)) (fun n => n % m) z).card:ℝ)≤(h:ℝ)/m+1 := by
  calc _ ≤ ((h/m:ℕ):ℝ)+1 := by exact_mod_cast phase_class_card b h m z
       _ ≤ _ := by gcongr;exact Nat.cast_div_le

theorem totalInfo_le_log_image {X Y : Type*} [DecidableEq Y] (I : Finset X) (f : X → Y) :
    totalInfo I f≤I.card*log (I.image f).card := by
  by_cases hi : I.Nonempty
  · have key := remaining_lower I hi f (le_refl (I.image f).card)
    have chain := uniform_chain I hi f
    rw [uniform_entropy] at chain
    have pn : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hi
    have py : (0:ℝ)<(I.image f).card := by exact_mod_cast card_pos.mpr (hi.image f)
    rw [log_div pn.ne' py.ne'] at key
    rw [mul_comm,←div_le_iff₀ pn]
    linarith only [chain,key]
  · rw [not_nonempty_iff_eq_empty.mp hi]
    simp [totalInfo]

#print axioms phase_class_real
#print axioms totalInfo_le_log_image
end
end Erdos478.WeightedInformation
