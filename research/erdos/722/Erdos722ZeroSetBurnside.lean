import Erdos722FixedBlockWeights
import Erdos722CountBinaryAffineFlats

/-! # Grouping the Burnside sum by the zero sets of fibre translations -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem zero_iff {d : ℕ} (t : Cube d → Fibre) (C : Finset (Cube d)) :
    zeroSites t=C ↔ ∀ x, t x=0 ↔ x∈C := by
  constructor
  · intro h x
    rw [←h]
    simp [zeroSites]
  · intro h
    ext x
    simp [zeroSites,h x]

theorem zero_set_count {d : ℕ} (C : Finset (Cube d)) :
    Nat.card {t : Cube d → Fibre // zeroSites t=C}=3^(2^d-C.card) := by
  let V (x : Cube d) := {v : Fibre // v=0 ↔ x∈C}
  let e : {t : Cube d → Fibre // zeroSites t=C} ≃ (∀ x, V x) :=
    { toFun := fun t x => ⟨t.val x,(zero_iff t.val C).mp t.prop x⟩
      invFun := fun u => ⟨fun x => (u x).val,(zero_iff _ _).mpr fun x => (u x).prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have vals (x : Cube d) : Nat.card (V x)=if x∈C then 1 else 3 := by
    by_cases h : x∈C
    · simp only [V,h,iff_true,if_true,Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
    · simp only [V,h,iff_false,if_false,Nat.card_eq_fintype_card]
      decide +kernel
  rw [Nat.card_congr e,Nat.card_pi,prod_congr rfl (fun x _ => vals x)]
  simp only [prod_ite,prod_const_one,one_mul,prod_const,filter_notMem_eq_sdiff,card_sdiff_of_subset
    (subset_univ C),card_univ,Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin]

private theorem identity_blocks {d : ℕ} (P : Rule (Cube d × Fibre)) :
    (pointForm (1 : Perm (Cube d)) 1 (0 : Cube d → Fibre)).finsetCongr.finsetCongr P.blocks=P.blocks := by
  have eq : pointForm (1 : Perm (Cube d)) 1 (0 : Cube d → Fibre)=1 := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    change (i,move 1 x+0)=(i,x)
    rw [move_one,add_zero]
  rw [eq]
  change (Equiv.refl _).finsetCongr.finsetCongr P.blocks=P.blocks
  rw [Equiv.finsetCongr_refl,Equiv.finsetCongr_refl,Equiv.refl_apply]

theorem zero_closed_of_fixed {d : ℕ} {M : Matching (Cube d)} {t : Cube d → Fibre}
    (pos : 0<fixedCount M t) : Closed (zeroSites t) := by
  obtain ⟨a,aut⟩ := Nat.card_pos_iff.mp pos |>.1
  intro x hx y hy z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  exact agreement_closed (full_compatible d M a) t 0 aut (identity_blocks _) (mem_filter.mp hx).2
    (mem_filter.mp hy).2 (mem_filter.mp hz).2

theorem flat_product_vanish {d : ℕ} (M : Matching (Cube d)) {C : Finset (Cube d)} (notFlat : ¬Closed C) :
    flatProduct C=0 := by
  let t (x : Cube d) : Fibre := if x∈C then 0 else (1,0)
  have zeros : zeroSites t=C := (zero_iff t C).mpr (by intro x;simp [t])
  rw [←zeros,←fixed_count_zero_set M]
  apply Nat.eq_zero_of_not_pos
  intro h
  exact notFlat (zeros ▸ zero_closed_of_fixed h)

theorem class_count_over_flats (d : ℕ) (hd : 3≤d) :
    (fillingClasses d hd).card*4^(2^d) =
      ∑ C : Finset (Cube d), if Closed C then 3^(2^d-C.card)*flatProduct C else 0 := by
  rw [filling_burnside]
  simp_rw [fixed_count_zero_set]
  rw [←Fintype.sum_fiberwise' zeroSites flatProduct]
  apply sum_congr rfl
  intro C _
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card,zero_set_count]
  by_cases h : Closed C
  · rw [if_pos h]
  · rw [if_neg h,flat_product_vanish (pathArray d hd) h,mul_zero]

#print axioms zero_set_count
#print axioms zero_closed_of_fixed
#print axioms flat_product_vanish
#print axioms class_count_over_flats
end
end Erdos722.PathTransport
