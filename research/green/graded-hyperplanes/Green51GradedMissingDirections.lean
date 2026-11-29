import Green51CubeIndependencePolynomials
import Green51TripleMissing

/-! # Rank-resolved counts from a complementary subspace -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Pointwise Polynomial Classical
variable {I U G : Type*} [AddCommGroup U] [Module F U] [AddCommGroup G] [Module F G]
    [DecidableEq U] [DecidableEq G] [Fintype I] [Fintype U] [Fintype G]

theorem embedded_polynomial (L : U →ₗ[F] G) (inj : Function.Injective L) (a : I → U) :
    ∃ w : ℕ, Fintype.card G = w*Fintype.card U ∧
      enumerator (fun i => L (a i)) = enumerator a ^ w := by
  classical
  let V := LinearMap.range L
  obtain ⟨W, h⟩ := V.exists_isCompl
  let e := ((LinearEquiv.refl F W).prodCongr (LinearEquiv.ofInjective L inj)).trans
    (W.prodEquivOfIsCompl V h.symm)
  refine ⟨Fintype.card W,?_, chart_polynomial a e.symm.toAddEquiv _ ?_⟩
  · simpa only [Fintype.card_prod] using Fintype.card_congr e.symm.toEquiv
  · intro i
    apply e.symm_apply_eq.mpr
    change L (a i) = ((0:W):G)+L (a i)
    simp

theorem row_frequency (a : I → G) (k : ℕ) :
    (univ.filter (fun B : Finset G => (∀ i, a i ∉ B+B) ∧ B.card=k)).card =
      (enumerator a).coeff k := by
  classical
  let free := fun B : Finset G => ∀ i, a i∉B+B
  let ex := setMaskEquiv a
  have counts (B : Subtype free) : weight (ex B).val=B.val.card := by
    change (∑ g : G, if decide (g∈B.val) then 1 else 0) = B.val.card
    simp
  let re : {B : Subtype free // B.val.card=k} ≃ {f : Masks a // weight f.val=k} :=
    ex.subtypeEquiv (fun B => by rw [counts])
  let fromSet := Equiv.subtypeSubtypeEquivSubtypeInter free (fun B => B.card=k)
  rw [enumerator_coeff,frequency]
  calc
    _ = Fintype.card {B : Finset G // free B ∧ B.card=k} := (Fintype.card_subtype _).symm
    _ = Fintype.card {f : Masks a // weight f.val=k} := Fintype.card_congr (fromSet.symm.trans re)
    _ = _ := Fintype.card_subtype _

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.embedded_polynomial
#print axioms Green51DirectionProfiles.row_frequency
