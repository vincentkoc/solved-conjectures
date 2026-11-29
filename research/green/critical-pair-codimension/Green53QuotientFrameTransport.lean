import Green53AffineQuotientChannels
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Transport between two surjections on the same binary vector space -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module F W]

def quotient_coordinates {n : ℕ} (Q : Cube n→ₗ[F] W) (R : W→ₗ[F] Cube n)
    (split : Q.comp R=LinearMap.id) : Cube n≃ₗ[F] W×Q.ker where
  toFun x := (Q x,⟨x-R (Q x),by
    change Q (x-R (Q x))=0
    rw [map_sub,show Q (R (Q x))=Q x from LinearMap.congr_fun split (Q x),sub_self]⟩)
  invFun z := R z.1+z.2.val
  left_inv x := by simp
  right_inv z := by
    have one : Q (R z.1)=z.1 := LinearMap.congr_fun split z.1
    have zero := LinearMap.mem_ker.mp z.2.property
    apply Prod.ext
    · simp [one,zero]
    · apply Subtype.ext; simp [one,zero]
  map_add' x y := by apply Prod.ext <;> simp <;> abel
  map_smul' c x := by apply Prod.ext <;> simp [smul_sub]

theorem quotient_transport {n : ℕ} (Q L : Cube n→ₗ[F] W) (q : Function.Surjective Q)
    (l : Function.Surjective L) : ∃ e : Frame n,Q.comp e.toLinearMap=L := by
  obtain ⟨R,hr⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr q)
  obtain ⟨S,hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr l)
  let f := quotient_coordinates Q R hr
  let g := quotient_coordinates L S hs
  have qr := Q.finrank_range_add_finrank_ker
  have lr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr q,finrank_top] at qr
  rw [LinearMap.range_eq_top.mpr l,finrank_top] at lr
  let h : L.ker≃ₗ[F] Q.ker := LinearEquiv.ofFinrankEq _ _ (by omega)
  let e := (g.trans ((LinearEquiv.refl F W).prodCongr h)).trans f.symm
  refine ⟨e,LinearMap.ext fun x => ?_⟩
  change Q (R (L x)+(h (g x).2).val)=L x
  rw [map_add,show Q (R (L x))=L x from LinearMap.congr_fun hr _,LinearMap.mem_ker.mp (h (g x).2).property,add_zero]

def read_quotient {n : ℕ} (Q : Cube n→ₗ[F] W) (g : Frame n) := fun j => Q (column g j)

theorem combine_read {n : ℕ} (Q : Cube n→ₗ[F] W) (g : Frame n) :
    combine (read_quotient Q g)=Q.comp g.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have decomp : ∑ j,x j • unit_word j=x := by funext j; simp [unit_word,Finset.sum_apply,Pi.single_apply]
  rw [←decomp,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,map_smul,combine_column]; rfl

theorem read_combine {n : ℕ} (w : Fin n→W) : read_quotient (combine w) (LinearEquiv.refl F _)=w := by
  funext j
  exact combine_column w j

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.quotient_coordinates
#print axioms Green53CriticalPairCodimension.quotient_transport
#print axioms Green53CriticalPairCodimension.read_quotient
#print axioms Green53CriticalPairCodimension.combine_read
#print axioms Green53CriticalPairCodimension.read_combine
