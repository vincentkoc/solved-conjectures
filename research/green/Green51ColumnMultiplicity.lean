import Green51ColumnFibres
import Green51RelationPermutations
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Stabilizers from linear changes preserving the column multiplicities -/

open Finset Green50Downsets Green51SimplexSection Green51SiteStabilizer
namespace Green51ColumnFibres

theorem total {P C U : Type*} [Fintype P] [Fintype C] [Fintype U] [DecidableEq C]
    (a : P → C) (r : U → Equiv.Perm C) :
    Nat.card {p : U × Equiv.Perm P // ∀ x,a (p.2 x)=r p.1 (a x)} =
      Nat.card {u : U // ∀ c,Fintype.card (Fibre a c)=Fintype.card (Fibre a (r u c))} *
      ∏ c,(Fintype.card (Fibre a c)).factorial := by
  classical
  let ok (u : U) := ∀ c,Fintype.card (Fibre a c)=Fintype.card (Fibre a (r u c))
  let mass := ∏ c,(Fintype.card (Fibre a c)).factorial
  have term (u : U) : Nat.card {s : Equiv.Perm P // ∀ x,a (s x)=r u (a x)} =
      if ok u then mass else 0 := by
    split_ifs with h
    · exact count a (r u) h
    · have : IsEmpty {s : Equiv.Perm P // ∀ x,a (s x)=r u (a x)} :=
        ⟨fun s => h (fun c => Fintype.card_congr (lifts a (r u) s c))⟩
      exact Nat.card_of_isEmpty
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (u : U) (s : Equiv.Perm P) => ∀ x,a (s x)=r u (a x))),Nat.card_sigma]
  simp_rw [term]
  rw [←Finset.sum_filter]
  simp [ok,mass,Nat.card_eq_fintype_card,Fintype.card_subtype]

end Green51ColumnFibres
namespace Green51NineteenSymmetry
local notation "F" => ZMod 2
local notation "V" => Cube 12

noncomputable def dualCoordinates (d : ℕ) : (Cube d →ₗ[F] F) ≃ₗ[F] Cube d :=
  ((Pi.basisFun F (Fin d)).dualBasis).equivFun

theorem dualCoordinates_apply {d : ℕ} (v : Cube d →ₗ[F] F) (i : Fin d) :
    dualCoordinates d v i=v (Pi.single i 1) := by
  simp [dualCoordinates,Module.Basis.equivFun_apply,Module.Basis.dualBasis_repr,Pi.basisFun_apply]

noncomputable def columnChange {d : ℕ} (u : Cube d ≃ₗ[F] Cube d) : Cube d ≃ₗ[F] Cube d :=
  ((dualCoordinates d).symm.trans u.symm.dualMap).trans (dualCoordinates d)

theorem columnChange_injective (d : ℕ) : Function.Injective (@columnChange d) := by
  intro u v h
  have same (f : Cube d →ₗ[F] F) := LinearEquiv.congr_fun h (dualCoordinates d f)
  have eval (x : Cube d) (i : Fin d) : u.symm x i=v.symm x i := by
    have a := (dualCoordinates d).injective (by
      simpa only [columnChange,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using same (LinearMap.proj i))
    exact LinearMap.congr_fun a x
  have hs : u.symm=v.symm := LinearEquiv.ext (fun x => funext (eval x))
  exact congrArg LinearEquiv.symm hs

noncomputable def columnChanges (d : ℕ) : Equiv.Perm (Cube d ≃ₗ[F] Cube d) := by
  have : Finite (Cube d ≃ₗ[F] Cube d) := Finite.of_injective (fun f : Cube d ≃ₗ[F] Cube d => (f : Cube d → Cube d)) DFunLike.coe_injective
  exact Equiv.ofBijective columnChange ⟨columnChange_injective d,
    Finite.surjective_of_injective (columnChange_injective d)⟩

end Green51NineteenSymmetry
#print axioms Green51ColumnFibres.total
#print axioms Green51NineteenSymmetry.dualCoordinates_apply
#print axioms Green51NineteenSymmetry.columnChanges
