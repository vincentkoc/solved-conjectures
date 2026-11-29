import Green51BinaryColumnWeights
import Green51AffineCodeOrbits

/-! # The binary MacWilliams extension theorem for coordinate permutations -/
open Finset Green50Downsets Green50Sharp
open scoped Classical
namespace Green51ColumnWeights
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {n : ℕ}

theorem permutation_of_equal_weights {T S : U →ₗ[F] Cube n}
    (weights : ∀x,(supp (T x)).card=(supp (S x)).card) :
    ∃e : Equiv.Perm (Fin n),∀i x,S x (e i)=T x i := by
  classical
  let fiber (L : U →ₗ[F] F) :
      {i // column T i=L} ≃ {i // column S i=L} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact equal_columns weights L)
  refine ⟨Equiv.ofFiberEquiv fiber,?_⟩
  intro i x
  exact LinearMap.congr_fun (Equiv.ofFiberEquiv_map fiber i) x

end Green51ColumnWeights
#print axioms Green51ColumnWeights.permutation_of_equal_weights

namespace Green51ColumnWeights
open Green50Downsets Green50Sharp Green51AffineCodeOrbits
local notation "F" => ZMod 2

theorem equivalent_of_isometry {n : ℕ} (C D : Submodule F (Cube n)) (e : C ≃ₗ[F] D)
    (weight : ∀x:C,(supp x.val).card=(supp (e x).val).card) : Equivalent C D := by
  classical
  obtain ⟨σ,h⟩ := permutation_of_equal_weights (T:=C.subtype) (S:=D.subtype.comp e.toLinearMap) weight
  have atx (u : C) (i) : (e u).val (σ i)=u.val i := h i u
  refine ⟨σ.symm,fun z => ⟨fun hz => ?_,fun hz => ?_⟩⟩
  · let u : C := ⟨z,hz⟩
    have eq : (e u).val=(fun i => z (σ.symm i)) := by
      funext i
      simpa [u] using atx u (σ.symm i)
    exact eq ▸ (e u).property
  · let v : D := ⟨fun i => z (σ.symm i),hz⟩
    have eq : (e.symm v).val=z := by
      funext i
      simpa [v] using (atx (e.symm v) i).symm
    exact eq ▸ (e.symm v).property

end Green51ColumnWeights
#print axioms Green51ColumnWeights.equivalent_of_isometry
