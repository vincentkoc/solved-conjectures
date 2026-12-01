import MinModulusCriticalRigidity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Few vectors in a low-dimensional subspace can have all coordinates in a prescribed alphabet. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Submodule Module

theorem coordinate_bound {K : Type} [Field K] {n : ℕ} (W : Submodule K (Fin n → K))
    (A : Finset K) (hA : A.Nonempty) (U : Finset (Fin n → K)) (inW : ∀ u ∈ U, u ∈ W)
    (inA : ∀ u ∈ U, ∀ j, u j ∈ A) : U.card ≤ A.card ^ finrank K W := by
  classical
  let f (j : Fin n) : Module.Dual K W := (LinearMap.proj j).comp W.subtype
  obtain ⟨ι,t,inj,span,indep⟩ := exists_linearIndependent' K f
  letI := Fintype.ofInjective t inj
  have dim : Fintype.card ι ≤ finrank K W := by simpa using indep.fintype_card_le_finrank
  let key (u : U) : ι → A := fun i => ⟨u.val (t i),inA _ u.property _⟩
  have unique : Function.Injective key := by
    intro u v h
    let x : W := ⟨u.val,inW _ u.property⟩
    let y : W := ⟨v.val,inW _ v.property⟩
    have equal (i : ι) : f (t i) x = f (t i) y :=
      congrArg Subtype.val (congrFun h i)
    have sub : Submodule.span K (Set.range (f ∘ t)) ≤
        LinearMap.ker (LinearMap.applyₗ (R:=K) (M₂:=K) (x-y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change f (t i) (x-y) = 0
      rw [map_sub,equal,sub_self]
    rw [span] at sub
    apply Subtype.ext
    funext j
    have hz := sub (Submodule.subset_span (Set.mem_range_self j))
    change f j (x-y) = 0 at hz
    exact sub_eq_zero.mp ((map_sub (f j) x y).symm.trans hz)
  have card := Fintype.card_le_of_injective _ unique
  simp only [Fintype.card_coe, Fintype.card_fun] at card
  exact card.trans (Nat.pow_le_pow_right (Finset.card_pos.mpr hA) dim)

#print axioms Arxiv.«2607.08366».CriticalProfiles.coordinate_bound

end Arxiv.«2607.08366».CriticalProfiles
