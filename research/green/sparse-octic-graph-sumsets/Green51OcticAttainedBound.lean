import Green51OcticTraceReduction
import Green51QuarticProportionBounds
import Green51OcticMissedRows

/-! # An upper bound attained by quartic subfamilies of the octic forms -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51QuarticGraphs Green51CubicOmissions
open scoped Classical

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem quartic_specialization {I : Type*} (u a b d z : I → K) (i : I) (x : K) :
    family u a b d 0 z i x=quartic (d i) (u i) (b i) (a i) (z i) x := by
  simp [family,shear,octicPart,quartic,cubic]
  ring

theorem octic_attained {r m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (room : r ≤ m) :
    ∃ u a b d e z : Fin (r+1) → K,
      (2:ℕ)^(r+1)*(missed (family u a b d e z)).card ≤ (2^m-1)*2^m := by
  obtain ⟨P,deg,cap⟩ := attained_upper dim odd room
  let c (j : ℕ) (i : Fin (r+1)) := (P i).coeff j
  refine ⟨c 3,c 1,c 2,c 4,0,c 0,?_⟩
  have eq : family (c 3) (c 1) (c 2) (c 4) 0 (c 0)=(fun i x => (P i).eval x) := by
    funext i x
    rw [quartic_specialization,quartic_eval (P i) (deg i) x]
  rw [eq]
  exact cap

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.quartic_specialization
#print axioms Green51TwistedGraphs.octic_attained
