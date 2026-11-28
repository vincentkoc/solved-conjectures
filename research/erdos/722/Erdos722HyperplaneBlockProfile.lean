import Erdos722FlatBlockProfile
import Erdos722IteratedSwitchCounts

/-! # The two cosets of a binary hyperplane have equal quadruple profiles -/
namespace Erdos722.BinaryFlats
open Finset FourPoint QuadSwitch
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def slice (q : ℕ) (a : ZMod 2) := (univ : Finset (Cube (q+1))).filter (fun x => x 0=a)

theorem slice_closed (q : ℕ) (a : ZMod 2) : Closed (slice q a) := by
  intro x hx y hy z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change x 0+y 0+z 0=a
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hz).2,CharTwo.add_self_eq_zero,zero_add]

theorem slice_card (q : ℕ) (a : ZMod 2) : (slice q a).card=2^q := by
  let e : (slice q a) ≃ Cube q :=
    { toFun := fun x => Fin.tail x.val
      invFun := fun y => ⟨Fin.cons a y,mem_filter.mpr ⟨mem_univ _,Fin.cons_zero ..⟩⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change Fin.cons a (Fin.tail x.val)=x.val
        exact (congrArg (fun v : ZMod 2 => Fin.cons v (Fin.tail x.val)) (mem_filter.mp x.prop).2.symm).trans (Fin.cons_self_tail _)
      right_inv := by intro y;funext j;exact Fin.cons_succ (α:=fun _ : Fin (q+1) => ZMod 2) a y j }
  rw [←Fintype.card_coe,Fintype.card_congr e]
  simp [Cube]

theorem total_intersections {I : Type*} [DecidableEq I] {H : Finset (Finset I)}
    (design : H.IsBlockDesign 3 4) (C : Finset I) :
    meets H C 0+meets H C 1+meets H C 2+meets H C 3+meets H C 4=H.card := by
  have sum := grouped_moment design C 0
  simpa only [Nat.choose_zero_right,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,
    sum_range_succ,sum_range_zero,zero_add] using sum.symm

private theorem compl_counts {I : Type*} [Fintype I] [DecidableEq I] {H : Finset (Finset I)}
    (design : H.IsBlockDesign 3 4) (C : Finset I) {j : ℕ} (cap : j≤4) :
    meets H Cᶜ j=meets H C (4-j) := by
  apply congrArg Finset.card
  ext B
  simp only [mem_filter]
  apply and_congr_right
  intro hb
  have h := card_sdiff_add_card_inter B C
  have n := design.1 B hb
  rw [←Finset.sdiff_eq_inter_compl]
  omega

/-- A hyperplane and its complementary coset contain equally many whole blocks;
each remaining block contains two points of the hyperplane. -/
theorem hyperplane_profile (q : ℕ) :
    let m := 2^q
    let n := 2^(q+1)
    oneInside n m=0 ∧ noneInside n m=fourInside m ∧
      twoInside n m+2*fourInside m=blockNumber n := by
  let C := slice q 0
  let H := (cubeRule (q+1)).blocks
  have complement : Cᶜ=slice q 1 := by
    ext x
    simpa only [C,slice,mem_compl,mem_filter,mem_univ,true_and] using
      (show ∀ z : ZMod 2, z≠0 ↔ z=1 by decide) (x 0)
  obtain ⟨a4,a3,a2,a1,a0⟩ := intersection_numbers (slice_closed q 0)
  rw [slice_card] at a4 a2 a1 a0
  have comp3 := no_three (slice_closed q 1)
  have comp4 := (intersection_numbers (slice_closed q 1)).1
  rw [slice_card] at comp4
  rw [←complement,compl_counts (cubeRule _).isBlockDesign C (by decide : 3≤4)] at comp3
  rw [←complement,compl_counts (cubeRule _).isBlockDesign C (by decide : 4≤4)] at comp4
  have tot := total_intersections (cubeRule (q+1)).isBlockDesign C
  have whole : H.card=blockNumber (2^(q+1)) := by
    rw [show H=(cubeRule (q+1)).blocks from rfl,base_block_count (cubeRule _).isBlockDesign]
    simp [blockNumber,Cube]
  change meets H C 0+meets H C 1+meets H C 2+meets H C 3+meets H C 4=H.card at tot
  change meets H C 1=0 at comp3
  change meets H C 0=_ at comp4
  change meets H C 4=_ at a4
  change meets H C 3=0 at a3
  change meets H C 2=_ at a2
  rw [comp3,a3,a2,a4,comp4,whole] at tot
  exact ⟨a1.symm.trans comp3,a0.symm.trans comp4,by omega⟩

#print axioms slice
#print axioms slice_closed
#print axioms slice_card
#print axioms total_intersections
#print axioms hyperplane_profile
end
end Erdos722.BinaryFlats
