import Erdos722BinaryScalarProbes

/-! # A Latin cube whose two common-period equations distinguish all three input sites -/
namespace Erdos722.IndexFourMotions
open Finset QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def shearSum (x y z : Fibre) : Fibre := (x.1+x.2+y.1+z.2, x.2+y.1+y.2+z.1)

def shearCube : Quasigroup :=
  ⟨fun a b c => symbols (shearSum (symbols.symm a) (symbols.symm b) (symbols.symm c)),by
    refine ⟨?_,?_,?_⟩
    · intro b c a a' h
      have inj : ∀ y z : Fibre,Function.Injective (fun x => shearSum x y z) := by decide +kernel
      exact symbols.symm.injective (inj _ _ (symbols.injective h))
    · intro a c b b' h
      have inj : ∀ x z : Fibre,Function.Injective (fun y => shearSum x y z) := by decide +kernel
      exact symbols.symm.injective (inj _ _ (symbols.injective h))
    · intro a b c c' h
      have inj : ∀ x y : Fibre,Function.Injective (fun z => shearSum x y z) := by decide +kernel
      exact symbols.symm.injective (inj _ _ (symbols.injective h))⟩

def shearDefect : Word →+ Fibre where
  toFun x := ((x 0).2+(x 2).1+(x 2).2,(x 1).1+(x 2).1+(x 2).2)
  map_zero' := by decide
  map_add' _ _ := by apply Prod.ext <;> dsimp <;> abel

theorem shear_defect (x : Word) : defect shearCube x=shearDefect x := by
  simp only [defect,value,shearCube,Equiv.symm_apply_apply]
  change shearSum (x 0) (x 1) (x 2)+total x=shearDefect x
  exact (by decide +kernel : ∀ v : Word,shearSum (v 0) (v 1) (v 2)+total v=shearDefect v) x

theorem shear_period (v : Word) : Period shearCube v ↔ shearDefect v=0 := by
  simp only [Period,shear_defect,map_add,add_eq_left]
  simp

def blockPair (B : Block d) := shearDefect.comp (restriction B)

theorem block_onto (B : Block d) : Function.Surjective (blockPair B) := by
  have onto : ∀ a : Fibre,∃ v : Word,shearDefect v=a := by decide +kernel
  intro a
  obtain ⟨v,eq⟩ := onto a
  obtain ⟨w,rfl⟩ := restriction_onto B v
  exact ⟨w,eq⟩

theorem probe_zero (B : Block d) (z : Scalars d) :
    rowMap (blockPair B) z=0 ↔ scalarRead B z=0 := by
  let u := scalarRead B z
  have equation (w : Fibre) : restriction B (liftScalar w z)=(fun j => u j • w) := funext (restrict_scalar B z w)
  change (shearDefect (restriction B (liftScalar (1,0) z)),shearDefect (restriction B (liftScalar (0,1) z)))=0 ↔ u=0
  rw [equation,equation]
  rw [funext_iff]
  exact (by decide +kernel : ∀ v : Fin 3 → ZMod 2,
    (shearDefect (fun j => v j • (1,0)),shearDefect (fun j => v j • (0,1)))=0 ↔ ∀ j,v j=0) u

#print axioms shear_period
#print axioms block_onto
#print axioms probe_zero
end
end Erdos722.IndexFourMotions
