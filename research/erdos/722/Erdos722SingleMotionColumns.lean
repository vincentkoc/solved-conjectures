import Erdos722BarycentricAgreementFaces

/-! # A motion supported on one basis coordinate -/
namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

/-- The motions of a maximal group, parameterized by their values on an affine basis. -/
structure Frame (d : ℕ) where
  extend : (Option (Fin d) → Fibre) →+ (Cube d → Fibre)
  recover : ∀ v i, extend v (mark i)=v i
  agreement : ∀ v w, TripleClosed (fun x => extend v x=extend w x)

namespace Frame
variable (F : Frame d)

def column (i : Option (Fin d)) (x : Cube d) : Fibre →+ Fibre where
  toFun a := F.extend (Pi.single i a) x
  map_zero' := by simp
  map_add' a b := by
    have eq := (AddMonoidHom.single (fun _ : Option (Fin d) => Fibre) i).map_add a b
    change F.extend (Pi.single i (a+b)) x=_
    rw [show Pi.single i (a+b)=(Pi.single i a : Option (Fin d) → Fibre)+Pi.single i b from eq,map_add]
    rfl

theorem column_mark (i j : Option (Fin d)) (a : Fibre) :
    F.column i (mark j) a=if i=j then a else 0 := by
  change F.extend (Pi.single i a) (mark j)=_
  rw [F.recover]
  simp [Pi.single_apply,eq_comm]

private theorem off_mark (i : Option (Fin d)) (a b : Fibre) (j : Option (Fin d)) (ij : i≠j) :
    F.extend (Pi.single i a) (mark j)=F.extend (Pi.single i b) (mark j) := by
  change F.column i (mark j) a=F.column i (mark j) b
  simp only [F.column_mark,if_neg ij]

theorem column_zero (hd : 2≤d) (i : Option (Fin d)) {x : Cube d} (hx : bit i x=0) (a : Fibre) :
    F.column i x a=0 := by
  obtain ⟨j,ij,_⟩ := third_index hd i i
  have eq := opposite_face ij (F.agreement (Pi.single i a) (Pi.single i 0))
    (F.off_mark i a 0) x hx
  change F.extend (Pi.single i a) x=_
  simpa only [Pi.single_zero,map_zero,Pi.zero_apply] using eq

theorem column_injective (hd : 2≤d) (i : Option (Fin d)) {x : Cube d} (hx : bit i x=1) :
    Function.Injective (F.column i x) := by
  obtain ⟨j,ij,_⟩ := third_index hd i i
  intro a b eq
  have all := from_active ij (F.agreement (Pi.single i a) (Pi.single i b))
    (F.off_mark i a b) hx eq
  simpa only [F.recover,Pi.single_eq_same] using all (mark i)

def chart (hd : 2≤d) (i : Option (Fin d)) (x : Cube d) (hx : bit i x=1) : Fibre ≃+ Fibre :=
  AddEquiv.ofBijective (F.column i x) (Finite.injective_iff_bijective.mp (F.column_injective hd i hx))

#print axioms column_zero
#print axioms column_injective
#print axioms chart
end Frame
end
end Erdos722.MaximalMotions
