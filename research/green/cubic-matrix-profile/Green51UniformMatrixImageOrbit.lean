import Green51CubicMatrixConditioning
import Green51InjectionSignalCounts

/-! # the exact missed-target count from the ranks of binary matrices -/

open scoped Pointwise

open Finset Green51FibreBalance Green51AdaptiveFlatIdentification
open scoped Classical

namespace Green51CubicMatrixProfile

variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [Fintype U] [Fintype W]

theorem move_nonzero {x y : W} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ g : W ≃ₗ[F] W, g x=y := by
  let b := (Module.finBasis F W).equivFun
  obtain ⟨g,hg⟩ := transport_vector ((b.map_ne_zero_iff).mpr nx) ((b.map_ne_zero_iff).mpr ny)
  exact ⟨(b.trans g).trans b.symm,by
    change b.symm (g (b x))=y
    rw [hg,LinearEquiv.symm_apply_apply]⟩

variable [Fintype (U →ₗ[F] W)]

theorem miss_same {x y : W} (nx : x ≠ 0) (ny : y ≠ 0) :
    (univ.filter (fun L : U →ₗ[F] W => x∉L.range)).card =
    (univ.filter (fun L : U →ₗ[F] W => y∉L.range)).card := by
  obtain ⟨g,hg⟩ := move_nonzero nx ny
  let e : (U →ₗ[F] W) ≃ (U →ₗ[F] W) :=
    { toFun := fun L => g.toLinearMap.comp L
      invFun := fun L => g.symm.toLinearMap.comp L
      left_inv := fun L => LinearMap.ext fun z => g.symm_apply_apply (L z)
      right_inv := fun L => LinearMap.ext fun z => g.apply_symm_apply (L z) }
  rw [card_filter,card_filter]
  apply Fintype.sum_equiv e
  intro L
  have eq : x∈L.range ↔ y∈(e L).range := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,(congrArg g hz).trans hg⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,g.injective (hz.trans hg.symm)⟩
  simp only [←eq]

theorem missing_mass (y : W) (nz : y ≠ 0) :
    (Fintype.card W-1)*(univ.filter (fun L : U →ₗ[F] W => y∉L.range)).card =
      ∑ L : U →ₗ[F] W, (Fintype.card W-2^(Module.finrank F L.range)) := by
  let D := (univ : Finset W).erase 0
  let M := (univ : Finset (U →ₗ[F] W))
  let rel (x : W) (L : U →ₗ[F] W) := x∉L.range
  let T := (M.filter fun L => y∉L.range).card
  have left : ∀ x∈D,(M.bipartiteAbove rel x).card=T := by
    intro x hx
    exact miss_same (mem_erase.mp hx).1 nz
  have right : ∀ L∈M,(D.bipartiteBelow rel L).card = Fintype.card W-2^(Module.finrank F L.range) := by
    intro L _
    have eq : D.bipartiteBelow rel L = univ \ (L.range : Set W).toFinset := by
      ext x
      by_cases zero : x=0
      · subst x
        simp [D,bipartiteBelow,rel]
      · simp [D,bipartiteBelow,rel,zero]
    have size : Fintype.card L.range=2^(Module.finrank F L.range) := by
      rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Set.toFinset_card]
    apply congrArg (fun n => Fintype.card W-n)
    rw [←Nat.card_eq_fintype_card] at size ⊢
    exact size
  have hc : D.card=Fintype.card W-1 := by simp [D]
  calc
    _ = ∑ _∈D,T := by simp [hc,T,M]
    _ = ∑ x∈D,(M.bipartiteAbove rel x).card := sum_congr rfl fun x hx => (left x hx).symm
    _ = ∑ L∈M,(D.bipartiteBelow rel L).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = _ := sum_congr rfl right

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.move_nonzero
#print axioms Green51CubicMatrixProfile.miss_same
#print axioms Green51CubicMatrixProfile.missing_mass
