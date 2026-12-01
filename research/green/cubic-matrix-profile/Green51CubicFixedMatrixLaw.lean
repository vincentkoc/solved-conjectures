import Green51BinaryMatrixImageLaw
import Green51CubicMatrixConditioning

/-! # which matrix probability gives the exact physical coverage rate -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51QuarticGraphs Green51PowerOrbitOptima
open Green51PowerSubspaceCovers Green51CubicRelationRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

noncomputable def shearRate (u z : I → K) (e : ℕ) : ℝ :=
  ((univ.filter (fun b : I → K => Covers u b z e)).card:ℝ)/Fintype.card (I → K)

theorem shear_law {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m)
    (u z : I → K) (nu : ∀ i,u i≠0) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    let V := (rightMap u 0 0).range
    let M := K →ₗ[F] ((I → F) ⧸ V)
    let y := -parityVector K I
    (y∉V → shearRate u z e=missed m (finrank F ((I → F) ⧸ V))) ∧
      (y∈V → shearRate u z e=(Nat.card {L : M // Function.Injective L}:ℝ)/Nat.card M) := by
  let V := (rightMap u 0 0).range
  let M := K →ₗ[F] ((I → F) ⧸ V)
  let y := V.mkQ (-parityVector K I)
  letI : Fintype ((I → F) ⧸ V) := Fintype.ofFinite _
  letI : Fintype M := Fintype.ofInjective (fun L : M => (L : K → ((I → F) ⧸ V))) DFunLike.coe_injective
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have h := conditional_count hm card u z nu e full
  let good (L : M) := (y=0 → Function.Injective L) ∧ (y≠0 → y∉L.range)
  change _ * Nat.card M= Nat.card {L : M // good L}*_ at h
  have eq : shearRate u z e=(Nat.card {L : M // good L}:ℝ)/Nat.card M := by
    unfold shearRate
    apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
      (by exact_mod_cast (ne_of_gt (Nat.card_pos (α := M))))).mpr
    exact_mod_cast h
  constructor
  · intro outside
    have hy : y≠0 := fun h => outside ((Submodule.Quotient.mk_eq_zero V).mp h)
    have cs : Nat.card {L : M // good L}=(univ.filter fun L : M => y∉L.range).card := by
      have peq : good = (fun L : M => y∉L.range) := funext fun L => propext
        ⟨fun hg => hg.2 hy,fun hm => ⟨fun eq => (hy eq).elim,fun _ => hm⟩⟩
      rw [peq]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype (fun L : M => y∉L.range)
    rw [eq,cs,Nat.card_eq_fintype_card]
    simpa only [dim] using uniform_image (U := K) y hy
  · intro inside
    have hy : y=0 := (Submodule.Quotient.mk_eq_zero V).mpr inside
    simpa only [good,hy,true_implies,ne_self_iff_false,false_implies,and_true] using eq

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.shearRate
#print axioms Green51CubicMatrixProfile.shear_law
