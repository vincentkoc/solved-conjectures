import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Packing binary parity-check columns -/

namespace Green51SmallColumns
open Finset
open scoped Classical
variable {ι K : Type*} [Fintype ι] [Fintype K] [AddCommGroup K] [Module (ZMod 2) K]
omit [Fintype ι] [Fintype K] in
theorem geometry (v : ι → K)
    (short : ∀ S : Finset ι, S.Nonempty → S.card < 4 → (∑ i ∈ S, v i) ≠ 0) :
    Function.Injective v ∧ ∀ i j k, v i + v j ≠ v k := by
  classical
  have nz (i : ι) : v i ≠ 0 := by simpa using short {i} (by simp) (by simp)
  have inj : Function.Injective v := by
    intro i j h
    by_contra ne
    have no := short {i,j} (by simp) (by simp [ne])
    exact no (by simp [ne,h,ZModModule.add_self])
  refine ⟨inj,?_⟩
  intro i j k h
  by_cases ij : i=j
  · subst j
    exact nz k (h.symm.trans (ZModModule.add_self _))
  by_cases ik : i=k
  · subst k
    exact nz j (add_left_cancel (h.trans (add_zero _).symm))
  by_cases jk : j=k
  · subst k
    exact nz i (add_right_cancel (h.trans (zero_add _).symm))
  have no := short {i,j,k} (by simp) (by simp [ij,ik,jk])
  exact no (by simp [ij,ik,jk,←add_assoc,h,ZModModule.add_self])

def split (v : ι → K) (z : ι) : ι ⊕ ι → K := Sum.elim v (fun i => v i + v z)

omit [Fintype ι] [Fintype K] [Module (ZMod 2) K] in
theorem split_injective (v : ι → K) (z : ι) (inj : Function.Injective v)
    (triangle : ∀ i j k, v i+v j ≠ v k) : Function.Injective (split v z) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (inj h)
    | inr j => exact (triangle j z i h.symm).elim
  | inr i =>
    cases y with
    | inl j => exact (triangle i z j h).elim
    | inr j => exact congrArg Sum.inr (inj (add_right_cancel h))

theorem bound (v : ι → K) (z : ι) (short : ∀ S : Finset ι, S.Nonempty → S.card < 4 → (∑ i ∈ S, v i) ≠ 0) :
    2*Fintype.card ι ≤ Fintype.card K := by
  obtain ⟨inj,tri⟩ := geometry v short
  simpa [two_mul] using Fintype.card_le_of_injective _ (split_injective v z inj tri)
end Green51SmallColumns

#print axioms Green51SmallColumns.geometry
#print axioms Green51SmallColumns.split
#print axioms Green51SmallColumns.split_injective
#print axioms Green51SmallColumns.bound
