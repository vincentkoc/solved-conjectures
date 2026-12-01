import Green51CommonBooleanZeros
import Green51LinearObservationMixing
import Green53TraceColourCoordinates

/-! # The positive density of an anchored observation in the independent model -/

open scoped Pointwise

open Finset Green51FibreBalance Green53PolynomialColours Green53TraceColours
open scoped Classical

namespace Green51TwistedGraphs

variable {U : Type*} [AddCommGroup U]

theorem add_constant {d : ℕ} {f : U → F} (hf : Degree d f) (b : F) :
    Degree d (fun x => f x+b) := by
  cases d with
  | zero => intro x;exact congrArg (fun v : F => v+b) (hf x)
  | succ d =>
    intro a
    have eq : fwdDiff a (fun x => f x+b)=fwdDiff a f := by
      funext x
      simp [fwdDiff]
    rw [eq]
    exact hf a

theorem add_additive {d : ℕ} {f : U → F} (hf : Degree (d+1) f) (e : U →+ F) :
    Degree (d+1) (fun x => f x+e x) := by
  intro a
  have eq : fwdDiff a (fun x => f x+e x)=(fun x => fwdDiff a f x+e a) := by
    funext x
    simp only [fwdDiff,map_add]
    abel
  rw [eq]
  exact add_constant (hf a) _

theorem independent_origin [Fintype U] {r d : ℕ} (P : U → Fin r → F)
    (A : U →+ (Fin r → F)) (anchor : P 0=0)
    (degrees : ∀ i,Degree (d+1) (fun x => P x i)) :
    (1:ℝ)/2^((d+1)*r) ≤ mass (fun xy : U×U => P xy.1+A xy.2) 0 := by
  classical
  let f (i : Fin r) (xy : U×U) := P xy.1 i+A xy.2 i
  have bounded (i : Fin r) : Degree (d+1) (f i) := by
    let e : (U×U) →+ F :=
      { toFun := fun xy => A xy.2 i
        map_zero' := by simp
        map_add' := by intro x y;simp }
    exact add_additive (degree_pullback (AddMonoidHom.fst U U) (degrees i)) e
  have each (i : Fin r) : f i 0=0 := by simp [f,anchor]
  have estimate := common_zeros (d+1) f bounded each
  have cond (xy : U×U) : (∀ i,f i xy=0) ↔ P xy.1+A xy.2=0 := by
    exact (funext_iff ..).symm
  simp only [cond,Fintype.card_fin] at estimate
  rw [mass,div_le_div_iff₀ (by positivity) (by exact_mod_cast Fintype.card_pos (α := U×U))]
  rw [one_mul]
  exact_mod_cast estimate

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.add_constant
#print axioms Green51TwistedGraphs.add_additive
#print axioms Green51TwistedGraphs.independent_origin
