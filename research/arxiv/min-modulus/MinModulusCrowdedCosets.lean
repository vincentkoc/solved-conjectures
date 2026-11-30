import MinModulusDenseSubgroupPacking
import MinModulusAnchorTranslation
/-! Consequences of concentrated residue classes for the canonical unique multiset-sum problem. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem coset_packing {A C : Finset (G N)} (v : IsValidMod A) (sub : C⊆A)
    (ne : C.Nonempty) (φ : G N →+ K) (same : ∀ b∈C,∀ a∈C,φ b=φ a) :
    2^(A.card-C.card) ≤ Fintype.card K*(kernelSize φ/2^(C.card-1)) := by
  classical
  obtain ⟨a,ha⟩ := ne
  let S := shifted A a
  let T := shifted C a
  let B := T.erase 0
  have bS : B ⊆ S.erase 0 := erase_subset_erase _ (image_subset_image sub)
  have hS : 0∈S := zero_mem (sub ha)
  have hT : 0∈T := zero_mem ha
  have H : ∀ b∈B,φ b=0 := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_of_mem_erase hb)
    rw [map_sub,same c hc a ha,sub_self]
  have P := packing (shift_valid v a) hS bS φ H
  have sz : B.card=C.card-1 := by change (T.erase 0).card=_;rw [card_erase_of_mem hT,shift_card]
  have Cpos := Finset.card_pos.mpr (show C.Nonempty from ⟨a,ha⟩)
  have cnt : (exterior S B).card=A.card-C.card := by
    rw [exterior,card_sdiff_of_subset bS,card_erase_of_mem hS,shift_card,sz]
    omega
  rwa [cnt,sz] at P

theorem crowded_coset {A C : Finset (G N)} (v : IsValidMod A) (sub : C⊆A)
    (ne : C.Nonempty) (φ : G N →+ K) (surj : Function.Surjective φ)
    (same : ∀ b∈C,∀ a∈C,φ b=φ a) (crowded : kernelSize φ < 2^C.card) :
    kernelSize φ*2^(A.card-C.card) ≤ N := by
  have cp := card_pos.mpr ne
  have eq : 2^C.card=2*2^(C.card-1) := by
    conv_lhs => rw [show C.card=C.card-1+1 by omega,pow_succ']
  have cap : kernelSize φ/2^(C.card-1) ≤ 1 := by
    rw [eq] at crowded
    have h := (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0<2) _)).mpr crowded
    omega
  have H := (coset_packing v sub ne φ same).trans (Nat.mul_le_mul_left _ cap)
  rw [Nat.mul_one] at H
  calc
    _ ≤ kernelSize φ*Fintype.card K := Nat.mul_le_mul_left _ H
    _ = N := (Nat.mul_comm ..).trans (size_eq φ surj).symm

theorem order_three_fiber {A : Finset (G N)} (v : IsValidMod A)
    (φ : G N →+ K) (surj : Function.Surjective φ) (three : kernelSize φ=3)
    {a b : G N} (ha : a∈A) (hb : b∈A) (ne : a≠b) (same : φ a=φ b) :
    3*2^(A.card-2) ≤ N := by
  let C : Finset (G N) := {a,b}
  have c : C.card=2 := by simp [C,ne]
  have p (x : G N) (h : x∈C) : φ x=φ a := by
    rcases Finset.mem_insert.mp h with rfl|h
    · rfl
    · rw [mem_singleton.mp h,same]
  have H := crowded_coset v (C:=C) (by intro x hx;rcases mem_insert.mp hx with eq|h;exact eq ▸ ha;exact (mem_singleton.mp h) ▸ hb)
    (show C.Nonempty from ⟨a,mem_insert_self ..⟩) φ surj
    (fun x hx z hz => (p x hx).trans (p z hz).symm) (by rw [three,c];decide)
  rwa [three,c] at H

theorem injective_below {A : Finset (G N)} (v : IsValidMod A)
    (φ : G N →+ K) (surj : Function.Surjective φ) (three : kernelSize φ=3)
    (small : N < 3*2^(A.card-2)) : Set.InjOn φ (A : Set (G N)) := by
  intro a ha b hb h
  by_contra n
  exact (not_lt_of_ge (order_three_fiber v φ surj three ha hb n h)) small

#print axioms Arxiv.«2607.08366».SubgroupPacking.coset_packing
#print axioms Arxiv.«2607.08366».SubgroupPacking.crowded_coset
#print axioms Arxiv.«2607.08366».SubgroupPacking.order_three_fiber
#print axioms Arxiv.«2607.08366».SubgroupPacking.injective_below
end Arxiv.«2607.08366».SubgroupPacking
