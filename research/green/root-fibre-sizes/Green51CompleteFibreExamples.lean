import Green51RankThreeGraphRoots
import Green51ExplicitFibreSizes

/-! # Surjective binary multiplication labels in every positive dimension -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green50Downsets Green51FibreGraphs Green51BoundaryPairs Green51OneHoleRoots Green51HyperplaneRoots
open scoped Classical Pointwise

theorem complete_cube {n : ℕ} (hn : 0<n) :
    ∃ f : GaloisField 2 n × GaloisField 2 n → Cube n, Complete f := by
  classical
  let E := GaloisField 2 n
  let e := LinearEquiv.ofFinrankEq (R:=ZMod 2) E (Cube n) (by
    rw [GaloisField.finrank 2 hn.ne']; simp [Cube])
  let f (z : E×E) := e (z.1*z.2)
  have good := mul_complete (K:=E)
  have comp : Complete f := by
    refine ⟨e.surjective.comp good.1,?_⟩
    intro a ha v
    obtain ⟨b,rfl⟩ := e.surjective v
    obtain ⟨x,h⟩ := good.2 a ha b
    exact ⟨x,(e.map_add _ _).symm.trans (congrArg e h)⟩
  exact ⟨f,comp⟩

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.complete_cube
