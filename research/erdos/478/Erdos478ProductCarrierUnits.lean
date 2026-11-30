import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic

/-! Removing zero from a multiplicative carrier costs at most a factor
of two in its doubling constant and never increases its size. -/
namespace Erdos478.MultiplicativeErasures
open Finset
open scoped Pointwise
noncomputable section

theorem carrier_units {F : Type*} [Field F] [DecidableEq F] (C : Finset F)
    {K : ℕ} (small : (C*C).card≤K*C.card) (non : ∃ x∈C,x≠0) :
    ∃ U : Finset Fˣ,U.card≤C.card ∧ (U*U).card≤(2*K)*U.card ∧
      ∀ x∈C,x≠0 → ∃ u∈U,(u:F)=x := by
  classical
  let A := C.erase 0
  let lift (a : A) : Fˣ := Units.mk0 a.val (mem_erase.mp a.prop).1
  let U := univ.image lift
  have inj : Function.Injective lift := fun _ _ eq => Subtype.ext (congrArg Units.val eq)
  have card : U.card=A.card := by rw [show U=univ.image lift from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have val (u : Fˣ) (hu : u∈U) : (u:F)∈C := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact (mem_erase.mp a.prop).2
  have bound : (U*U).card≤(C*C).card := by
    rw [←card_image_of_injective (U*U) (Units.val_injective (α:=F))]
    apply card_le_card
    rintro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hu
    exact mem_mul.mpr ⟨_,val _ ha,_,val _ hb,rfl⟩
  obtain ⟨x,xc,nx⟩ := non
  have positive : 0<A.card := card_pos.mpr ⟨x,mem_erase.mpr ⟨nx,xc⟩⟩
  have few : C.card≤2*A.card := by
    by_cases zero : 0∈C
    · have eq := card_erase_add_one zero
      change C.card≤2*(C.erase 0).card
      dsimp [A] at positive
      omega
    · rw [show A=C from erase_eq_of_notMem zero];omega
  refine ⟨U,card ▸ card_erase_le ..,bound.trans (small.trans ?_),?_⟩
  · rw [card]
    exact (Nat.mul_le_mul_left K few).trans_eq (by ring)
  · intro a ha nz
    let z : A := ⟨a,mem_erase.mpr ⟨nz,ha⟩⟩
    exact ⟨lift z,mem_image_of_mem _ (mem_univ z),rfl⟩

#print axioms carrier_units
end
end Erdos478.MultiplicativeErasures
