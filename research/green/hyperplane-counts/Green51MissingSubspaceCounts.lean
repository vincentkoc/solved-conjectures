import Green51MissingCubeCounts
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! # Splitting off the spanned directions -/

open scoped Pointwise

namespace Green51DirectionCounts
variable {I U G : Type*} [AddCommGroup U] [Module F U] [AddCommGroup G] [Module F G]
    [DecidableEq U] [DecidableEq G] [Fintype I] [Fintype U] [Fintype G]

theorem embedded_count (L : U →ₗ[F] G) (inj : Function.Injective L) (a : I → U) :
    ∃ w : ℕ, Fintype.card G = w * Fintype.card U ∧
      Fintype.card (Masks (fun i => L (a i))) = Fintype.card (Masks a)^w := by
  classical
  let V := LinearMap.range L
  obtain ⟨W, h⟩ := V.exists_isCompl
  let k : U ≃ₗ[F] V := LinearEquiv.ofInjective L inj
  let s := W.prodEquivOfIsCompl V h.symm
  let c : (W × U) ≃ₗ[F] G := ((LinearEquiv.refl F W).prodCongr k).trans s
  have act (v : U) : c (0,v) = L v := by
    change ((0 : W) : G) + L v = L v
    simp
  refine ⟨Fintype.card W, ?_, ?_⟩
  · simpa only [Fintype.card_prod] using Fintype.card_congr c.symm.toEquiv
  · apply chart_count a c.symm.toAddEquiv
    intro i
    exact c.symm_apply_eq.mpr (act (a i)).symm

theorem masks_as_sets {a : I → G} (B : Finset G) :
    Avoid a (fun x => decide (x ∈ B)) ↔ ∀ i, a i ∉ B+B := by
  constructor
  · intro valid i mem
    obtain ⟨x,hx,y,hy,eq⟩ := Finset.mem_add.mp mem
    have h := valid i x (by simpa using hx)
    have same : x+a i = y := by rw [← eq, ← add_assoc, ZModModule.add_self, zero_add]
    simp [same,hy] at h
  · intro free i x hx
    simp only [decide_eq_true_eq] at hx
    apply decide_eq_false_iff_not.mpr
    intro mem
    exact free i (Finset.mem_add.mpr ⟨x, hx, x+a i, mem, by rw [← add_assoc,ZModModule.add_self,zero_add]⟩)

def setMaskEquiv (a : I → G) : {B : Finset G // ∀ i, a i ∉ B+B} ≃ Masks a where
  toFun B := ⟨fun x => decide (x ∈ B.val), (masks_as_sets B.val).2 B.property⟩
  invFun f := ⟨Finset.univ.filter (fun x => f.val x = true), by
    apply (masks_as_sets _).1
    simpa using f.property⟩
  left_inv B := by apply Subtype.ext; ext x; simp
  right_inv f := by apply Subtype.ext; funext x; simp

end Green51DirectionCounts

#print axioms Green51DirectionCounts.embedded_count
#print axioms Green51DirectionCounts.masks_as_sets
#print axioms Green51DirectionCounts.setMaskEquiv
